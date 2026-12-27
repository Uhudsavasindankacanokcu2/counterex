//! Importers translating finite-state TLA+ / PlusCal (`.tla`) and Alloy (`.als`)
//! subset specifications into runnable `.cx` model IR for `counterex check`.

use std::collections::{BTreeMap, BTreeSet};

/// Auto-detect `.tla` (TLA+/PlusCal) or `.als` (Alloy) specifications and translate
/// them to `.cx` model IR. Native `.cx` specs are returned unchanged.
pub fn auto_translate_spec(hint: &str, content: &str) -> Result<String, String> {
    let low_hint = hint.to_ascii_lowercase();
    let trimmed = content.trim_start();
    if trimmed.starts_with("model ") {
        return Ok(content.to_string());
    }
    if low_hint.ends_with(".tla")
        || content.contains("---- MODULE")
        || content.contains("--algorithm")
        || (content.contains("VARIABLES") && content.contains("=="))
    {
        return import_tla_to_cx(content);
    }
    if low_hint.ends_with(".als")
        || (content.contains("sig ") && (content.contains("pred ") || content.contains("assert ")))
    {
        return import_alloy_to_cx(content);
    }
    Ok(content.to_string())
}

/// Translate a finite-state TLA+ or PlusCal specification subset into `.cx` IR.
pub fn import_tla_to_cx(src: &str) -> Result<String, String> {
    if src.contains("--algorithm") {
        return import_pluscal_to_cx(src);
    }

    let mut module_name = "tla_model".to_string();
    let mut vars: Vec<String> = Vec::new();
    let mut defs: BTreeMap<String, String> = BTreeMap::new();
    let mut explicit_invariants: BTreeSet<String> = BTreeSet::new();

    // Strip block comments (* ... *) and line comments \* ...
    let cleaned = strip_tla_comments(src);

    let mut cur_def: Option<(String, String)> = None;
    for raw_line in cleaned.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with("====") {
            continue;
        }
        if line.contains("MODULE ") {
            if let Some(pos) = line.find("MODULE ") {
                let rest = line[pos + 7..].trim();
                if let Some(name) = rest.split_whitespace().next() {
                    let clean_name = sanitize_ident(name.trim_matches('-'));
                    if !clean_name.is_empty() {
                        module_name = clean_name;
                    }
                }
            }
            continue;
        }
        if line.starts_with("EXTENDS ")
            || line.starts_with("CONSTANTS ")
            || line.starts_with("CONSTANT ")
        {
            continue;
        }
        if let Some(rest) = line
            .strip_prefix("VARIABLES ")
            .or_else(|| line.strip_prefix("VARIABLE "))
        {
            for tok in rest.split(',') {
                let v = sanitize_ident(tok);
                if !v.is_empty() && !vars.contains(&v) {
                    vars.push(v);
                }
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("INVARIANT ") {
            let inv = sanitize_ident(rest);
            if !inv.is_empty() {
                explicit_invariants.insert(inv);
            }
            continue;
        }
        if let Some(eq_pos) = line.find("==") {
            if let Some((k, v)) = cur_def.take() {
                defs.insert(k, v);
            }
            let lhs = sanitize_ident(&line[..eq_pos]);
            let rhs = line[eq_pos + 2..].trim().to_string();
            if !lhs.is_empty() {
                cur_def = Some((lhs, rhs));
            }
        } else if let Some((_, ref mut body)) = cur_def {
            body.push(' ');
            body.push_str(line);
        }
    }
    if let Some((k, v)) = cur_def.take() {
        defs.insert(k, v);
    }

    if vars.is_empty() {
        return Err("TLA+ spec missing VARIABLES declaration".to_string());
    }

    // Parse initial values from Init.
    let mut inits: BTreeMap<String, i64> = BTreeMap::new();
    if let Some(init_body) = defs.get("Init") {
        for conj in split_tla_conjuncts(init_body) {
            if let Some((lhs, rhs)) = split_single_eq(&conj) {
                let v = sanitize_ident(lhs);
                if vars.contains(&v) {
                    let val = parse_tla_const(rhs);
                    inits.insert(v, val);
                }
            }
        }
    }

    // Parse variable domains from TypeOK / TypeInv if present.
    let mut domains: BTreeMap<String, (i64, i64)> = BTreeMap::new();
    for key in ["TypeOK", "TypeInv", "TypeInvariant"] {
        if let Some(tbody) = defs.get(key) {
            for conj in split_tla_conjuncts(tbody) {
                if let Some(pos) = conj.find("\\in") {
                    let v = sanitize_ident(&conj[..pos]);
                    let rhs = conj[pos + 3..].trim();
                    if vars.contains(&v) {
                        if let Some((lo, hi)) = parse_tla_domain(rhs) {
                            domains.insert(v, (lo, hi));
                        }
                    }
                }
            }
        }
    }

    // Determine action names from Next (e.g. `Next == A \/ B \/ C`) or all non-meta defs.
    let mut action_names: Vec<String> = Vec::new();
    if let Some(next_body) = defs.get("Next") {
        for part in next_body.split("\\/") {
            let name = sanitize_ident(part.trim().trim_matches(|c| c == '(' || c == ')'));
            if !name.is_empty() && defs.contains_key(&name) && !action_names.contains(&name) {
                action_names.push(name);
            }
        }
    }

    let meta_names = [
        "Init",
        "Next",
        "Spec",
        "Vars",
        "TypeOK",
        "TypeInv",
        "TypeInvariant",
    ];
    for name in defs.keys() {
        if meta_names.contains(&name.as_str()) {
            continue;
        }
        let low = name.to_ascii_lowercase();
        let is_inv = explicit_invariants.contains(name)
            || low.starts_with("inv")
            || low.contains("safety")
            || low.contains("mutex")
            || low.contains("exclusion");
        if is_inv {
            explicit_invariants.insert(name.clone());
        } else if action_names.is_empty() && defs[name].contains('\'') {
            action_names.push(name.clone());
        }
    }

    if action_names.is_empty() {
        return Err("TLA+ spec contains no translatable transition actions".to_string());
    }

    let mut cx = String::new();
    cx.push_str(&format!("// Translated from TLA+ module {}\n", module_name));
    cx.push_str(&format!("model {} {{\n", module_name));
    for v in &vars {
        let init = *inits.get(v).unwrap_or(&0);
        let (lo, hi) = domains
            .get(v)
            .copied()
            .unwrap_or_else(|| (init.min(0), init.max(10)));
        cx.push_str(&format!("  var {}: {}..{} = {}\n", v, lo, hi, init));
    }

    for aname in &action_names {
        let Some(body) = defs.get(aname) else {
            continue;
        };
        let mut guards = Vec::new();
        let mut updates = Vec::new();
        for conj in split_tla_conjuncts(body) {
            let t = conj.trim();
            if t.is_empty() || t.starts_with("UNCHANGED") {
                continue;
            }
            if let Some((lhs, rhs)) = split_primed_assign(t) {
                let v = sanitize_ident(lhs);
                if vars.contains(&v) {
                    updates.push(format!("{} = {};", v, translate_tla_expr(rhs)));
                }
            } else {
                let g = translate_tla_expr(t);
                if !g.is_empty() {
                    guards.push(g);
                }
            }
        }
        let guard_str = if guards.is_empty() {
            "true".to_string()
        } else {
            guards.join(" && ")
        };
        let actor = infer_actor_from_name(aname);
        cx.push_str(&format!(
            "  action {} actor {} when {} {{\n",
            aname, actor, guard_str
        ));
        for u in updates {
            cx.push_str(&format!("    {}\n", u));
        }
        cx.push_str("  }\n");
    }

    for inv_name in &explicit_invariants {
        if let Some(body) = defs.get(inv_name) {
            cx.push_str(&format!(
                "  invariant {}: {}\n",
                inv_name,
                translate_tla_expr(body)
            ));
        }
    }
    cx.push_str("}\n");
    Ok(cx)
}

fn import_pluscal_to_cx(src: &str) -> Result<String, String> {
    let mut name = "pluscal_model".to_string();
    let mut vars: Vec<(String, i64)> = Vec::new();
    let mut actions: Vec<(String, String, Vec<String>)> = Vec::new();
    let mut invariants: Vec<(String, String)> = Vec::new();

    if let Some(pos) = src.find("--algorithm") {
        let after = src[pos + "--algorithm".len()..].trim_start();
        if let Some(nm) = after.split_whitespace().next() {
            let clean = sanitize_ident(nm.trim_end_matches('{'));
            if !clean.is_empty() {
                name = clean;
            }
        }
    }

    for raw in src.lines() {
        let line = raw.trim();
        if let Some(rest) = line
            .strip_prefix("variables ")
            .or_else(|| line.strip_prefix("variable "))
        {
            for part in rest.trim_end_matches(';').split(',') {
                if let Some((k, v)) = part.split_once('=') {
                    let vn = sanitize_ident(k);
                    if !vn.is_empty() {
                        vars.push((vn, parse_tla_const(v)));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("assert ") {
            let expr = translate_tla_expr(rest.trim_end_matches(';'));
            invariants.push((format!("assert_{}", invariants.len() + 1), expr));
        } else if let Some((lbl, rest)) = line.split_once(':') {
            let lbl_clean = sanitize_ident(lbl);
            if !lbl_clean.is_empty() && rest.contains(":=") {
                let mut updates = Vec::new();
                for stmt in rest.split(';') {
                    if let Some((lhs, rhs)) = stmt.split_once(":=") {
                        let v = sanitize_ident(lhs);
                        if !v.is_empty() {
                            updates.push(format!("{} = {};", v, translate_tla_expr(rhs)));
                        }
                    }
                }
                if !updates.is_empty() {
                    actions.push((lbl_clean, "true".to_string(), updates));
                }
            }
        }
    }

    if vars.is_empty() {
        return Err("PlusCal algorithm missing variables declaration".to_string());
    }

    let mut cx = format!("// Translated from PlusCal {}\nmodel {} {{\n", name, name);
    for (v, init) in &vars {
        cx.push_str(&format!(
            "  var {}: {}..{} = {}\n",
            v,
            (*init).min(0),
            (*init).max(10),
            init
        ));
    }
    for (aname, guard, updates) in &actions {
        cx.push_str(&format!(
            "  action {} actor {} when {} {{\n",
            aname,
            infer_actor_from_name(aname),
            guard
        ));
        for u in updates {
            cx.push_str(&format!("    {}\n", u));
        }
        cx.push_str("  }\n");
    }
    for (iname, expr) in &invariants {
        cx.push_str(&format!("  invariant {}: {}\n", iname, expr));
    }
    cx.push_str("}\n");
    Ok(cx)
}

/// Translate a finite-state Alloy (`.als`) subset specification into `.cx` IR.
pub fn import_alloy_to_cx(src: &str) -> Result<String, String> {
    let mut model_name = "alloy_model".to_string();
    let mut vars: Vec<(String, i64, i64)> = Vec::new();
    let mut inits: BTreeMap<String, i64> = BTreeMap::new();
    let mut actions: Vec<(String, String, Vec<String>)> = Vec::new();
    let mut invariants: Vec<(String, String)> = Vec::new();
    let mut domain_hints: BTreeMap<String, (i64, i64)> = BTreeMap::new();

    // Parse optional `// domain: var lo..hi` hints.
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("// domain:") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() >= 2 {
                if let Some((lo, hi)) = parse_range_pair(parts[1]) {
                    domain_hints.insert(sanitize_ident(parts[0]), (lo, hi));
                }
            }
        }
        if let Some(rest) = t.strip_prefix("module ") {
            let clean = sanitize_ident(rest.split('/').next_back().unwrap_or(rest));
            if !clean.is_empty() {
                model_name = clean;
            }
        }
    }

    let cleaned = strip_alloy_comments(src);
    let blocks = extract_braced_blocks(&cleaned);

    for (header, body) in &blocks {
        let h = header.trim();
        if h.starts_with("sig ") || h.starts_with("one sig ") {
            for field_raw in body.split([',', '\n']) {
                let f = field_raw.trim();
                if f.is_empty() {
                    continue;
                }
                if let Some((lhs, rhs)) = f.split_once(':') {
                    let vname = sanitize_ident(lhs.trim_start_matches("var ").trim());
                    let ty = rhs.trim().to_ascii_lowercase();
                    if !vname.is_empty() {
                        let (lo, hi) = domain_hints.get(&vname).copied().unwrap_or_else(|| {
                            if ty.contains("bool") {
                                (0, 1)
                            } else {
                                (0, 10)
                            }
                        });
                        if !vars.iter().any(|(n, _, _)| n == &vname) {
                            vars.push((vname, lo, hi));
                        }
                    }
                }
            }
        } else if let Some(rest) = h.strip_prefix("pred ") {
            let pname = sanitize_ident(rest.split(['[', '(', ' ']).next().unwrap_or("step"));
            if pname.eq_ignore_ascii_case("init") {
                for line in split_alloy_clauses(body) {
                    if let Some((lhs, rhs)) = split_single_eq(&line) {
                        let v = strip_dot_prefix(lhs);
                        inits.insert(v, parse_tla_const(rhs));
                    }
                }
            } else if !pname.is_empty() {
                let mut guards = Vec::new();
                let mut updates = Vec::new();
                for clause in split_alloy_clauses(body) {
                    if let Some((lhs, rhs)) = split_primed_assign(&clause) {
                        let v = strip_dot_prefix(lhs);
                        updates.push(format!("{} = {};", v, translate_alloy_expr(rhs)));
                    } else {
                        let g = translate_alloy_expr(&clause);
                        if !g.is_empty() {
                            guards.push(g);
                        }
                    }
                }
                if !updates.is_empty() {
                    let guard = if guards.is_empty() {
                        "true".to_string()
                    } else {
                        guards.join(" && ")
                    };
                    actions.push((pname, guard, updates));
                }
            }
        } else if let Some(rest) = h.strip_prefix("assert ") {
            let aname = sanitize_ident(rest.split_whitespace().next().unwrap_or("safety"));
            let clauses: Vec<String> = split_alloy_clauses(body)
                .into_iter()
                .map(|c| translate_alloy_expr(&c))
                .filter(|c| !c.is_empty())
                .collect();
            if !clauses.is_empty() {
                invariants.push((aname, clauses.join(" && ")));
            }
        }
    }

    if vars.is_empty() {
        return Err("Alloy spec missing state sig fields".to_string());
    }
    if actions.is_empty() {
        return Err("Alloy spec missing transition pred blocks".to_string());
    }

    let mut cx = format!(
        "// Translated from Alloy module {}\nmodel {} {{\n",
        model_name, model_name
    );
    for (v, lo, hi) in &vars {
        let init = *inits.get(v).unwrap_or(&0);
        cx.push_str(&format!(
            "  var {}: {}..{} = {}\n",
            v,
            (*lo).min(init),
            (*hi).max(init),
            init
        ));
    }
    for (aname, guard, updates) in &actions {
        cx.push_str(&format!(
            "  action {} actor {} when {} {{\n",
            aname,
            infer_actor_from_name(aname),
            guard
        ));
        for u in updates {
            cx.push_str(&format!("    {}\n", u));
        }
        cx.push_str("  }\n");
    }
    for (iname, expr) in &invariants {
        cx.push_str(&format!("  invariant {}: {}\n", iname, expr));
    }
    cx.push_str("}\n");
    Ok(cx)
}

fn strip_tla_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b')') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'\\' && bytes[i + 1] == b'*' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn strip_alloy_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let cut = line
            .find("//")
            .or_else(|| line.find("--"))
            .unwrap_or(line.len());
        out.push_str(&line[..cut]);
        out.push('\n');
    }
    out
}

fn extract_braced_blocks(src: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut header_start = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let header = src[header_start..i]
                .lines()
                .rev()
                .find(|l| !l.trim().is_empty())
                .unwrap_or("")
                .trim()
                .to_string();
            let body_start = i + 1;
            let mut depth = 1usize;
            i += 1;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'{' {
                    depth += 1;
                } else if bytes[i] == b'}' {
                    depth -= 1;
                }
                i += 1;
            }
            let body_end = i.saturating_sub(1);
            if !header.is_empty() && body_end >= body_start {
                out.push((header, src[body_start..body_end].to_string()));
            }
            header_start = i;
        } else {
            i += 1;
        }
    }
    out
}

fn split_tla_conjuncts(body: &str) -> Vec<String> {
    body.split("/\\")
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect()
}

fn split_alloy_clauses(body: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in body.lines() {
        let t = line.trim().trim_end_matches(';');
        if t.is_empty() {
            continue;
        }
        for part in t.split("&&") {
            let p = part.trim();
            if !p.is_empty() {
                out.push(p.to_string());
            }
        }
    }
    out
}

fn split_primed_assign(clause: &str) -> Option<(&str, &str)> {
    let prime_pos = clause.find('\'')?;
    let lhs = clause[..prime_pos].trim();
    let after = clause[prime_pos + 1..].trim_start();
    let rhs = after.strip_prefix('=')?.trim();
    if rhs.starts_with('=') {
        return None;
    }
    Some((lhs, rhs))
}

fn split_single_eq(clause: &str) -> Option<(&str, &str)> {
    let bytes = clause.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b'=' {
            let prev = if i > 0 { bytes[i - 1] } else { 0 };
            let next = bytes.get(i + 1).copied().unwrap_or(0);
            if !matches!(prev, b'!' | b'<' | b'>' | b'/' | b'=') && !matches!(next, b'=' | b'>') {
                return Some((clause[..i].trim(), clause[i + 1..].trim()));
            }
        }
    }
    None
}

fn parse_tla_const(s: &str) -> i64 {
    let t = s.trim();
    if t.eq_ignore_ascii_case("true") {
        return 1;
    }
    if t.eq_ignore_ascii_case("false") {
        return 0;
    }
    t.parse::<i64>().unwrap_or(0)
}

fn parse_tla_domain(rhs: &str) -> Option<(i64, i64)> {
    let t = rhs.trim();
    if t.eq_ignore_ascii_case("BOOLEAN") {
        return Some((0, 1));
    }
    if let Some((lo, hi)) = parse_range_pair(t) {
        return Some((lo, hi));
    }
    if t.starts_with('{') && t.ends_with('}') {
        let nums: Vec<i64> = t[1..t.len() - 1]
            .split(',')
            .filter_map(|p| p.trim().parse::<i64>().ok())
            .collect();
        if let (Some(&mn), Some(&mx)) = (nums.iter().min(), nums.iter().max()) {
            return Some((mn, mx));
        }
    }
    None
}

fn parse_range_pair(s: &str) -> Option<(i64, i64)> {
    let (a, b) = s.split_once("..")?;
    let lo = a.trim().parse::<i64>().ok()?;
    let hi = b.trim().parse::<i64>().ok()?;
    Some((lo, hi))
}

fn translate_tla_expr(expr: &str) -> String {
    let s = expr
        .replace("/\\", " && ")
        .replace("\\/", " || ")
        .replace("/=", " != ")
        .replace('#', " != ")
        .replace('~', "!")
        .replace("TRUE", "1")
        .replace("FALSE", "0");
    replace_single_eq_with_eqeq(&s)
}

fn translate_alloy_expr(expr: &str) -> String {
    let mut s = String::new();
    for tok in expr.split_whitespace() {
        let mapped = match tok {
            "and" => "&&".to_string(),
            "or" => "||".to_string(),
            "not" => "!".to_string(),
            "implies" => "=>".to_string(),
            "true" | "True" => "1".to_string(),
            "false" | "False" => "0".to_string(),
            other => {
                if let Some((_, field)) = other.split_once('.') {
                    field.to_string()
                } else {
                    other.to_string()
                }
            }
        };
        if !s.is_empty() {
            s.push(' ');
        }
        s.push_str(&mapped);
    }
    replace_single_eq_with_eqeq(&s)
}

fn replace_single_eq_with_eqeq(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len() + 8);
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'=' {
            let prev = if i > 0 { bytes[i - 1] } else { 0 };
            let next = bytes.get(i + 1).copied().unwrap_or(0);
            if matches!(prev, b'!' | b'<' | b'>' | b'=') || matches!(next, b'=' | b'>') {
                out.push('=');
            } else {
                out.push_str("==");
            }
        } else {
            out.push(bytes[i] as char);
        }
        i += 1;
    }
    out.trim().to_string()
}

fn strip_dot_prefix(s: &str) -> String {
    let t = s.trim();
    if let Some((_, field)) = t.rsplit_once('.') {
        sanitize_ident(field)
    } else {
        sanitize_ident(t)
    }
}

fn sanitize_ident(s: &str) -> String {
    let mut out = String::new();
    for ch in s.trim().chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        }
    }
    out
}

fn infer_actor_from_name(name: &str) -> String {
    let low = name.to_ascii_lowercase();
    if let Some((prefix, _)) = low.split_once('_') {
        if !prefix.is_empty() {
            return prefix.to_string();
        }
    }
    "system".to_string()
}
