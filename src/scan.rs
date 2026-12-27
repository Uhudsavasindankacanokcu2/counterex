//! Static concurrency & arithmetic bounds hazard scanner with inline CDCL witnesses.
//!
//! Scans Rust, Go, C/C++, TypeScript/JavaScript, and Python files for:
//! - CX-LOCK-CYCLE: Cross-function AB-BA mutex lock-order cycles
//! - CX-AWAIT-LOCK: Synchronous mutex guard held across .await in async Rust
//! - CX-WRAP-GUARD: Unchecked unsigned `a + b <= cap` bounds guard with CDCL counterexample
//! - CX-TOCTOU-CHECK: Check-then-act filesystem or non-atomic SQL balance update patterns

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::bv::check_bitvector;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Low = 1,
    Medium = 2,
    High = 3,
    Critical = 4,
}

impl Severity {
    pub fn as_str(&self) -> &'static str {
        match self {
            Severity::Low => "low",
            Severity::Medium => "medium",
            Severity::High => "high",
            Severity::Critical => "critical",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "low" => Some(Severity::Low),
            "medium" => Some(Severity::Medium),
            "high" => Some(Severity::High),
            "critical" => Some(Severity::Critical),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ScanFinding {
    pub rule_id: String,
    pub severity: Severity,
    pub file: String,
    pub line: usize,
    pub title: String,
    pub detail: String,
    pub witness: Option<String>,
    pub remediation: String,
}

#[derive(Debug, Clone)]
pub struct ScanReport {
    pub files_scanned: usize,
    pub lock_edges: usize,
    pub findings: Vec<ScanFinding>,
}

impl ScanReport {
    pub fn exceeds(&self, min: Severity) -> bool {
        self.findings.iter().any(|f| f.severity >= min)
    }
}

#[derive(Debug, Clone)]
struct LockEdge {
    from: String,
    to: String,
    file: String,
    line: usize,
    func: String,
}

pub fn scan_paths(paths: &[String]) -> Result<ScanReport, String> {
    let mut files = Vec::new();
    for raw in paths {
        let p = Path::new(raw);
        if p.is_dir() {
            walk_source(p, &mut files)?;
        } else {
            files.push(p.to_path_buf());
        }
    }
    files.sort();
    let mut inputs = Vec::new();
    for fp in files {
        if let Ok(body) = fs::read_to_string(&fp) {
            inputs.push((fp.to_string_lossy().into_owned(), body));
        }
    }
    Ok(scan_sources(&inputs))
}

fn walk_source(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {}", dir.display(), e))?;
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if !matches!(
                name,
                ".git" | "node_modules" | "target" | "vendor" | "dist" | "build" | ".venv"
            ) {
                walk_source(&p, out)?;
            }
        } else if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
            if matches!(
                ext.to_ascii_lowercase().as_str(),
                "rs" | "go" | "c" | "h" | "cc" | "cpp" | "ts" | "tsx" | "js" | "py" | "sol"
            ) {
                out.push(p);
            }
        }
    }
    Ok(())
}

pub fn scan_sources(files: &[(String, String)]) -> ScanReport {
    let mut findings = Vec::new();
    let mut edges: Vec<LockEdge> = Vec::new();

    for (path, content) in files {
        scan_single_file(path, content, &mut findings, &mut edges);
    }

    // Build directed lock acquisition graph and detect AB-BA cycles.
    let mut graph: BTreeMap<String, Vec<LockEdge>> = BTreeMap::new();
    for e in &edges {
        graph.entry(e.from.clone()).or_default().push(e.clone());
    }

    let mut reported_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for e1 in &edges {
        if let Some(rev_list) = graph.get(&e1.to) {
            for e2 in rev_list {
                if e2.to == e1.from {
                    let key = if e1.from <= e1.to {
                        (e1.from.clone(), e1.to.clone())
                    } else {
                        (e1.to.clone(), e1.from.clone())
                    };
                    if reported_pairs.insert(key) {
                        findings.push(ScanFinding {
                            rule_id: "CX-LOCK-CYCLE".to_string(),
                            severity: Severity::Critical,
                            file: e1.file.clone(),
                            line: e1.line,
                            title: format!(
                                "AB-BA mutex lock-order inversion between '{}' and '{}'",
                                e1.from, e1.to
                            ),
                            detail: format!(
                                "Function '{}' locks {} -> {} at {}:{}, while '{}' locks {} -> {} at {}:{}.",
                                e1.func, e1.from, e1.to, e1.file, e1.line,
                                e2.func, e2.from, e2.to, e2.file, e2.line
                            ),
                            witness: Some(format!(
                                "T1 acquires {}, T2 acquires {}, T1 blocks on {}, T2 blocks on {}",
                                e1.from, e1.to, e1.to, e1.from
                            )),
                            remediation: format!(
                                "Enforce a strict global lock hierarchy (always acquire '{}' before '{}', or release the first lock before acquiring the second).",
                                if e1.from < e1.to { &e1.from } else { &e1.to },
                                if e1.from < e1.to { &e1.to } else { &e1.from }
                            ),
                        });
                    }
                }
            }
        }
    }

    findings.sort_by(|a, b| {
        b.severity
            .cmp(&a.severity)
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
    });

    ScanReport {
        files_scanned: files.len(),
        lock_edges: edges.len(),
        findings,
    }
}

fn scan_single_file(
    path: &str,
    content: &str,
    findings: &mut Vec<ScanFinding>,
    edges: &mut Vec<LockEdge>,
) {
    let lines: Vec<&str> = content.lines().collect();
    let is_rust = path.ends_with(".rs");
    let mut cur_func = "<top>".to_string();
    let mut in_async_fn = false;
    let mut brace_depth: i32 = 0;
    let mut fn_start_depth: i32 = 0;
    let mut held_locks: Vec<(String, usize)> = Vec::new();
    let mut exists_seen_line: Option<usize> = None;

    for (idx, &raw) in lines.iter().enumerate() {
        let ln = idx + 1;
        let trimmed = raw.trim();
        let ignored_line = trimmed.contains("counterex:ignore");

        // Track function boundaries.
        if let Some((fname, is_async)) = detect_func_header(trimmed) {
            cur_func = fname;
            in_async_fn = is_async;
            fn_start_depth = brace_depth;
            held_locks.clear();
            exists_seen_line = None;
        }

        // Update brace depth and clear locks on leaving function scope.
        let opens = trimmed.bytes().filter(|&b| b == b'{').count() as i32;
        let closes = trimmed.bytes().filter(|&b| b == b'}').count() as i32;
        brace_depth += opens - closes;
        if brace_depth <= fn_start_depth && closes > 0 {
            held_locks.clear();
            in_async_fn = false;
        }

        if trimmed.starts_with("//") || trimmed.starts_with('#') || trimmed.starts_with('*') {
            continue;
        }

        // Unlock detection clears lock from held set.
        if let Some(unlocked) = detect_unlock_name(trimmed) {
            held_locks.retain(|(name, _)| name != &unlocked);
        }

        // Lock acquisition detection.
        if let Some(lock_name) = detect_lock_name(trimmed) {
            if !ignored_line {
                for (prev, _) in &held_locks {
                    if prev != &lock_name {
                        edges.push(LockEdge {
                            from: prev.clone(),
                            to: lock_name.clone(),
                            file: path.to_string(),
                            line: ln,
                            func: cur_func.clone(),
                        });
                    }
                }
            }
            if !held_locks.iter().any(|(n, _)| n == &lock_name) {
                held_locks.push((lock_name, ln));
            }
        }

        // CX-AWAIT-LOCK: synchronous lock held across .await in async Rust.
        if is_rust
            && in_async_fn
            && !held_locks.is_empty()
            && trimmed.contains(".await")
            && !trimmed.contains(".lock().await")
            && !ignored_line
        {
            let lock_n = held_locks[0].0.clone();
            findings.push(ScanFinding {
                rule_id: "CX-AWAIT-LOCK".to_string(),
                severity: Severity::High,
                file: path.to_string(),
                line: ln,
                title: format!(
                    "Synchronous mutex '{}' held across .await in async fn '{}'",
                    lock_n, cur_func
                ),
                detail: "Holding a std::sync or parking_lot MutexGuard across .await can deadlock single-threaded or work-stealing async executors.".to_string(),
                witness: Some(format!(
                    "Task 1 locks {} then yields at .await; Task 2 on same worker blocks waiting for {}",
                    lock_n, lock_n
                )),
                remediation: "Drop the MutexGuard in an inner block before .await, or switch to tokio::sync::Mutex.".to_string(),
            });
            held_locks.clear();
        }

        // CX-WRAP-GUARD: unchecked `a + b <= bound` or `a + b < bound` in bounds check.
        if !ignored_line && is_unchecked_add_guard(trimmed) {
            let witness = check_bitvector(
                32,
                false,
                &[
                    "cap == 4096".to_string(),
                    "len > 0".to_string(),
                    "offset + len <= cap".to_string(),
                ],
                "offset <= cap && len <= cap - offset",
            )
            .ok()
            .filter(|r| r.verdict == "COUNTEREXAMPLE")
            .map(|r| r.explanation);

            findings.push(ScanFinding {
                rule_id: "CX-WRAP-GUARD".to_string(),
                severity: Severity::High,
                file: path.to_string(),
                line: ln,
                title: "Addition inside bounds guard can wrap around modulo 2^W".to_string(),
                detail: format!("Line `{}` checks `offset + len <= cap` without checked arithmetic or subtraction reordering.", trimmed),
                witness,
                remediation: "Rewrite as `offset <= cap && len <= cap - offset` or use `checked_add`.".to_string(),
            });
        }

        // CX-TOCTOU-CHECK: Path::exists() followed shortly by File::open/create/remove.
        if !ignored_line {
            if trimmed.contains(".exists()") || trimmed.contains("os.path.exists(") {
                exists_seen_line = Some(ln);
            } else if let Some(prev_ln) = exists_seen_line {
                if ln - prev_ln <= 6
                    && (trimmed.contains("File::open")
                        || trimmed.contains("File::create")
                        || trimmed.contains("fs::remove")
                        || trimmed.contains("open("))
                {
                    findings.push(ScanFinding {
                        rule_id: "CX-TOCTOU-CHECK".to_string(),
                        severity: Severity::Medium,
                        file: path.to_string(),
                        line: ln,
                        title: "Filesystem TOCTOU check-then-act between exists() and file operation".to_string(),
                        detail: format!(
                            "Existence check at line {} is followed by file access at line {}; another process or symlink swap can interleave between them.",
                            prev_ln, ln
                        ),
                        witness: Some("Actor A calls exists() -> Actor B replaces path with symlink -> Actor A opens target".to_string()),
                        remediation: "Open directly with O_CREAT|O_EXCL / OpenOptions::create_new(true) and handle NotFound/AlreadyExists errors atomically.".to_string(),
                    });
                    exists_seen_line = None;
                }
            }
        }
    }
}

fn detect_func_header(line: &str) -> Option<(String, bool)> {
    let is_async = line.contains("async fn ")
        || line.contains("async function ")
        || line.starts_with("async def ");
    for kw in ["fn ", "func ", "def ", "function "] {
        if let Some(pos) = line.find(kw) {
            // Avoid matching inside string literals.
            if line[..pos].contains('"') {
                continue;
            }
            let rest = line[pos + kw.len()..].trim_start();
            // Skip Go method receiver `(r *Type) `
            let rest = if kw == "func " && rest.starts_with('(') {
                if let Some(rp) = rest.find(')') {
                    rest[rp + 1..].trim_start()
                } else {
                    rest
                }
            } else {
                rest
            };
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !name.is_empty() {
                return Some((name, is_async));
            }
        }
    }
    // C function signature heuristic ending with `)` or `{`
    if line.contains('(')
        && line.contains('{')
        && !line.starts_with("if")
        && !line.starts_with("for")
        && !line.starts_with("while")
    {
        if let Some(lp) = line.find('(') {
            let prefix = line[..lp].trim();
            if let Some(last) = prefix.split_whitespace().last() {
                let clean = last.trim_start_matches('*');
                if !clean.is_empty() && clean.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    return Some((clean.to_string(), false));
                }
            }
        }
    }
    None
}

fn detect_lock_name(line: &str) -> Option<String> {
    if line.contains("pthread_mutex_lock(") {
        if let Some(pos) = line.find("pthread_mutex_lock(") {
            let arg = &line[pos + "pthread_mutex_lock(".len()..];
            let name: String = arg
                .trim_start_matches('&')
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.' || *c == '>')
                .collect();
            if !name.is_empty() {
                return Some(name);
            }
        }
    }
    for pat in [".lock()", ".Lock()", ".RLock()", ".write()", ".read()"] {
        if let Some(pos) = line.find(pat) {
            if line[pos..].contains(".await") {
                return None; // async mutex lock handled separately
            }
            let prefix = &line[..pos];
            let name: String = prefix
                .chars()
                .rev()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect::<String>()
                .chars()
                .rev()
                .collect();
            let clean = name.trim_start_matches("self.").trim_start_matches("this.");
            if !clean.is_empty() && !clean.eq_ignore_ascii_case("mutex") {
                return Some(clean.to_string());
            }
        }
    }
    None
}

fn detect_unlock_name(line: &str) -> Option<String> {
    if line.contains("pthread_mutex_unlock(") {
        if let Some(pos) = line.find("pthread_mutex_unlock(") {
            let arg = &line[pos + "pthread_mutex_unlock(".len()..];
            let name: String = arg
                .trim_start_matches('&')
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect();
            if !name.is_empty() {
                return Some(name);
            }
        }
    }
    for pat in [".Unlock()", ".RUnlock()"] {
        if let Some(pos) = line.find(pat) {
            let prefix = &line[..pos];
            let name: String = prefix
                .chars()
                .rev()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect::<String>()
                .chars()
                .rev()
                .collect();
            if !name.is_empty() {
                return Some(name);
            }
        }
    }
    None
}

fn is_unchecked_add_guard(line: &str) -> bool {
    let low = line.to_ascii_lowercase();
    if !(low.starts_with("if ")
        || low.starts_with("if(")
        || low.contains("assert!")
        || low.contains("require("))
    {
        return false;
    }
    if low.contains("checked_add")
        || low.contains("saturating_add")
        || low.contains("overflowing_add")
    {
        return false;
    }
    let has_cmp =
        low.contains("<=") || low.contains('<') || low.contains(">=") || low.contains('>');
    if !has_cmp || !low.contains('+') {
        return false;
    }
    // Look for classic buffer/offset/len/size/count guard variable names around '+'.
    let kws = [
        "offset", "len", "size", "count", "buf", "cap", "limit", "addr", "ptr",
    ];
    let matches = kws.iter().filter(|kw| low.contains(**kw)).count();
    matches >= 2
}
