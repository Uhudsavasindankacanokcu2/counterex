//! Text, JSON, SARIF 2.1.0, GitHub PR comment, and zero-CDN HTML reports for counterex.

use crate::bv::BvCheckResult;
use crate::json::escape_json;
use crate::model::{CheckReport, TraceStep};
use crate::scan::{ScanReport, Severity};

pub fn format_bv_text(r: &BvCheckResult) -> String {
    let kind = if r.signed { "i" } else { "u" };
    let mut out = format!(
        "counterex overflow  [{}]  ({}{}, {} vars, {} clauses, {} conflicts, {:.2} ms)\n",
        r.verdict, kind, r.width, r.sat_vars, r.sat_clauses, r.conflicts, r.elapsed_ms
    );
    if !r.assumptions.is_empty() {
        out.push_str(&format!("  assume: {}\n", r.assumptions.join(" && ")));
    }
    out.push_str(&format!("  assert: {}\n", r.assertion));
    if r.verdict == "COUNTEREXAMPLE" {
        out.push_str("  witness:\n");
        for (k, v) in &r.assignment {
            out.push_str(&format!("    {} = {} (0x{:x})\n", k, v, v));
        }
    } else {
        out.push_str(&format!("  proof:  {}\n", r.explanation));
    }
    out
}

pub fn format_bv_json(r: &BvCheckResult) -> String {
    let assign: Vec<String> = r
        .assignment
        .iter()
        .map(|(k, v)| format!("{}:{}", escape_json(k), v))
        .collect();
    let assums: Vec<String> = r.assumptions.iter().map(|a| escape_json(a)).collect();
    format!(
        "{{\n  \"verdict\": {},\n  \"width\": {},\n  \"signed\": {},\n  \"assumptions\": [{}],\n  \"assertion\": {},\n  \"assignment\": {{{}}},\n  \"sat_vars\": {},\n  \"sat_clauses\": {},\n  \"conflicts\": {},\n  \"elapsed_ms\": {:.3},\n  \"explanation\": {}\n}}\n",
        escape_json(&r.verdict),
        r.width,
        r.signed,
        assums.join(", "),
        escape_json(&r.assertion),
        assign.join(", "),
        r.sat_vars,
        r.sat_clauses,
        r.conflicts,
        r.elapsed_ms,
        escape_json(&r.explanation),
    )
}

pub fn format_model_text(r: &CheckReport) -> String {
    let sym = if r.symmetry_groups > 0 {
        format!("  symmetry_groups={}", r.symmetry_groups)
    } else {
        String::new()
    };
    let mut out = format!(
        "counterex check  [{}]  model={}  states={}  transitions={}  max_depth={}{}  ({:.2} ms)\n",
        r.verdict,
        r.model_name,
        r.states_explored,
        r.transitions_explored,
        r.max_depth,
        sym,
        r.elapsed_ms
    );
    if let Some(v) = &r.violation {
        out.push_str(&format!(
            "\nViolation [{}] property={}\n  {}\n\nShortest Counterexample Trace ({} step(s)):\n",
            v.kind,
            v.property,
            v.detail,
            v.trace.len().saturating_sub(1)
        ));
        for step in &v.trace {
            let cyc = if step.is_cycle_entry { " [CYCLE]" } else { "" };
            let delta = if step.changes.is_empty() {
                format_state_inline(&step.state)
            } else {
                step.changes.join(", ")
            };
            out.push_str(&format!(
                "  #{:<2} [{:<12}] {:<24}{}  {}\n",
                step.step, step.actor, step.action, cyc, delta
            ));
        }
    } else if r.verdict == "VERIFIED" {
        out.push_str("  All invariants, deadlock checks, and liveness properties verified across all reachable states.\n");
    } else {
        out.push_str("  State exploration limit reached without finding a violation.\n");
    }
    out
}

pub fn format_model_json(r: &CheckReport) -> String {
    let viol_json = match &r.violation {
        None => "null".to_string(),
        Some(v) => {
            let steps: Vec<String> = v
                .trace
                .iter()
                .map(|s| {
                    let st: Vec<String> = s
                        .state
                        .iter()
                        .map(|(k, val)| format!("{}:{}", escape_json(k), val))
                        .collect();
                    let ch: Vec<String> = s.changes.iter().map(|c| escape_json(c)).collect();
                    format!(
                        "{{\"step\":{},\"actor\":{},\"action\":{},\"cycle_entry\":{},\"changes\":[{}],\"state\":{{{}}}}}",
                        s.step,
                        escape_json(&s.actor),
                        escape_json(&s.action),
                        s.is_cycle_entry,
                        ch.join(","),
                        st.join(",")
                    )
                })
                .collect();
            format!(
                "{{\"kind\":{},\"property\":{},\"detail\":{},\"trace\":[{}]}}",
                escape_json(&v.kind),
                escape_json(&v.property),
                escape_json(&v.detail),
                steps.join(",")
            )
        }
    };
    format!(
        "{{\n  \"model\": {},\n  \"verdict\": {},\n  \"states_explored\": {},\n  \"transitions_explored\": {},\n  \"max_depth\": {},\n  \"elapsed_ms\": {:.3},\n  \"violation\": {}\n}}\n",
        escape_json(&r.model_name),
        escape_json(&r.verdict),
        r.states_explored,
        r.transitions_explored,
        r.max_depth,
        r.elapsed_ms,
        viol_json
    )
}

pub fn format_scan_text(r: &ScanReport) -> String {
    let status = if r.findings.is_empty() {
        "PASS".to_string()
    } else {
        format!("{} finding(s)", r.findings.len())
    };
    let mut out = format!(
        "counterex scan  [{}]  ({} file(s), {} lock-order edge(s))\n",
        status, r.files_scanned, r.lock_edges
    );
    if r.findings.is_empty() {
        out.push_str("  no concurrency or bounds-wrap hazards detected.\n");
        return out;
    }
    for f in &r.findings {
        out.push_str(&format!(
            "  [{:<8}] {:<16} {}:{}  {}\n",
            f.severity.as_str().to_ascii_uppercase(),
            f.rule_id,
            f.file,
            f.line,
            f.title
        ));
        out.push_str(&format!("             detail:  {}\n", f.detail));
        if let Some(w) = &f.witness {
            out.push_str(&format!("             witness: {}\n", w));
        }
        out.push_str(&format!("             fix:     {}\n", f.remediation));
    }
    out
}

pub fn format_scan_json(r: &ScanReport) -> String {
    let items: Vec<String> = r
        .findings
        .iter()
        .map(|f| {
            let w = match &f.witness {
                Some(s) => escape_json(s),
                None => "null".to_string(),
            };
            format!(
                "    {{\"rule_id\":{},\"severity\":{},\"file\":{},\"line\":{},\"title\":{},\"detail\":{},\"witness\":{},\"remediation\":{}}}",
                escape_json(&f.rule_id),
                escape_json(f.severity.as_str()),
                escape_json(&f.file),
                f.line,
                escape_json(&f.title),
                escape_json(&f.detail),
                w,
                escape_json(&f.remediation)
            )
        })
        .collect();
    format!(
        "{{\n  \"files_scanned\": {},\n  \"lock_edges\": {},\n  \"findings\": [\n{}\n  ]\n}}\n",
        r.files_scanned,
        r.lock_edges,
        items.join(",\n")
    )
}

pub fn format_scan_sarif(r: &ScanReport, version: &str) -> String {
    let results: Vec<String> = r
        .findings
        .iter()
        .map(|f| {
            let lvl = match f.severity {
                Severity::Critical | Severity::High => "error",
                Severity::Medium => "warning",
                Severity::Low => "note",
            };
            let msg = match &f.witness {
                Some(w) => format!("{}. {} Witness: {} Fix: {}", f.title, f.detail, w, f.remediation),
                None => format!("{}. {} Fix: {}", f.title, f.detail, f.remediation),
            };
            format!(
                "        {{\"ruleId\":{},\"level\":{},\"message\":{{\"text\":{}}},\"locations\":[{{\"physicalLocation\":{{\"artifactLocation\":{{\"uri\":{}}},\"region\":{{\"startLine\":{}}}}}}}]}}",
                escape_json(&f.rule_id),
                escape_json(lvl),
                escape_json(&msg),
                escape_json(&f.file),
                f.line.max(1)
            )
        })
        .collect();
    format!(
        "{{\n  \"$schema\": \"https://json.schemastore.org/sarif-2.1.0.json\",\n  \"version\": \"2.1.0\",\n  \"runs\": [{{\n    \"tool\": {{\"driver\": {{\"name\": \"counterex\", \"version\": {}, \"informationUri\": \"https://github.com/Uhudsavasindankacanokcu2/counterex\"}}}},\n    \"results\": [\n{}\n    ]\n  }}]\n}}\n",
        escape_json(version),
        results.join(",\n")
    )
}

pub fn format_scan_pr_comment(r: &ScanReport) -> String {
    let mut out = String::from("<!-- counterex-pr-comment -->\n");
    out.push_str(&format!(
        "### counterex Concurrency & Bounds Audit ({} file(s), {} finding(s))\n\n",
        r.files_scanned,
        r.findings.len()
    ));
    if r.findings.is_empty() {
        out.push_str(
            "No AB-BA lock cycles, async mutex holds, or wrapping bounds guards detected.\n",
        );
        return out;
    }
    out.push_str(
        "| Severity | Rule | Location | Finding & Witness |\n| :--- | :--- | :--- | :--- |\n",
    );
    for f in &r.findings {
        let w = f
            .witness
            .as_deref()
            .map(|s| format!(" (`{}`)", s))
            .unwrap_or_default();
        out.push_str(&format!(
            "| **{}** | `{}` | `{}:{}` | {}{} |\n",
            f.severity.as_str().to_ascii_uppercase(),
            f.rule_id,
            f.file,
            f.line,
            f.title,
            w
        ));
    }
    out
}

/// Renders a standalone, zero-CDN dark-mode HTML report with an inline SVG Actor Swimlane diagram.
pub fn render_model_html(r: &CheckReport) -> String {
    let (badge_cls, viol_block, svg_block) = match &r.violation {
        None => (
            "ok",
            "<p class=\"ok\">VERIFIED: No invariant, deadlock, or liveness violations found across all reachable states.</p>".to_string(),
            String::new(),
        ),
        Some(v) => {
            let mut rows = String::new();
            for s in &v.trace {
                let delta = if s.changes.is_empty() {
                    format_state_inline(&s.state)
                } else {
                    s.changes.join(", ")
                };
                rows.push_str(&format!(
                    "<tr><td><code>#{}</code></td><td><code>{}</code></td><td><strong>{}</strong>{}</td><td><code>{}</code></td></tr>",
                    s.step,
                    html_escape(&s.actor),
                    html_escape(&s.action),
                    if s.is_cycle_entry { " <span class=\"cyc\">CYCLE</span>" } else { "" },
                    html_escape(&delta)
                ));
            }
            let block = format!(
                "<div class=\"alert\"><strong>[{}] {}</strong> &middot; {}</div><h2>Shortest Counterexample Trace</h2><table><thead><tr><th>Step</th><th>Actor</th><th>Action</th><th>State Delta</th></tr></thead><tbody>{}</tbody></table>",
                html_escape(&v.kind),
                html_escape(&v.property),
                html_escape(&v.detail),
                rows
            );
            let svg = render_swimlane_svg(&v.trace);
            ("crit", block, svg)
        }
    };

    format!(
        r#"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width,initial-scale=1" />
<title>counterex - {model}</title>
<style>
:root{{color-scheme:dark;--bg:#111110;--card:#181816;--line:#2a2a26;--fg:#f4f3ee;--muted:#9e9b90;--ok:#34d399;--crit:#f43f5e;--accent:#38bdf8;--warn:#f59e0b}}
*{{box-sizing:border-box}}body{{margin:0;padding:32px;background:var(--bg);color:var(--fg);font:14px/1.55 ui-monospace,SFMono-Regular,Menlo,monospace}}
.wrap{{max-width:1040px;margin:0 auto}}h1{{margin:0 0 6px;font-size:20px}}h2{{margin:26px 0 10px;font-size:13px;color:var(--muted);text-transform:uppercase;letter-spacing:.08em}}
.grid{{display:grid;grid-template-columns:repeat(auto-fit,minmax(160px,1fr));gap:12px;margin:18px 0}}
.kpi{{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:14px}}.kpi .l{{font-size:11px;color:var(--muted);text-transform:uppercase}}.kpi .v{{font-size:20px;font-weight:700}}
.ok{{color:var(--ok)}}.crit{{color:var(--crit)}}.alert{{background:#2c0b16;border:1px solid #881337;color:#fda4af;padding:12px 14px;border-radius:8px;margin:14px 0}}
table{{width:100%;border-collapse:collapse;background:var(--card);border:1px solid var(--line);border-radius:8px;overflow:hidden}}
th,td{{padding:10px 12px;border-bottom:1px solid var(--line);text-align:left}}th{{color:var(--muted);font-size:11px;text-transform:uppercase}}
.cyc{{background:#422006;color:#fde047;padding:2px 6px;border-radius:4px;font-size:11px}}
.svgbox{{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:14px;overflow-x:auto}}
</style>
</head>
<body>
<div class="wrap">
  <h1>counterex State-Space Verification Report</h1>
  <div style="color:var(--muted)">Model: <code>{model}</code></div>
  <div class="grid">
    <div class="kpi"><div class="l">Verdict</div><div class="v {badge_cls}">{verdict}</div></div>
    <div class="kpi"><div class="l">States</div><div class="v">{states}</div></div>
    <div class="kpi"><div class="l">Transitions</div><div class="v">{trans}</div></div>
    <div class="kpi"><div class="l">Max Depth</div><div class="v">{depth}</div></div>
    <div class="kpi"><div class="l">Elapsed</div><div class="v">{ms:.2} ms</div></div>
  </div>
  {svg_block}
  {viol_block}
</div>
</body>
</html>
"#,
        model = html_escape(&r.model_name),
        badge_cls = badge_cls,
        verdict = html_escape(&r.verdict),
        states = r.states_explored,
        trans = r.transitions_explored,
        depth = r.max_depth,
        ms = r.elapsed_ms,
        svg_block = svg_block,
        viol_block = viol_block
    )
}

fn render_swimlane_svg(trace: &[TraceStep]) -> String {
    let mut actors: Vec<String> = Vec::new();
    for s in trace {
        if !actors.contains(&s.actor) {
            actors.push(s.actor.clone());
        }
    }
    let col_w = 190usize;
    let width = (actors.len().max(2) * col_w + 80).max(520);
    let height = trace.len() * 44 + 74;
    let mut body = String::new();
    for (i, a) in actors.iter().enumerate() {
        let x = 60 + i * col_w + col_w / 2;
        body.push_str(&format!(
            "<rect x=\"{}\" y=\"12\" width=\"130\" height=\"28\" rx=\"6\" fill=\"#242420\" stroke=\"#3f3f38\"/><text x=\"{}\" y=\"30\" text-anchor=\"middle\" fill=\"#f4f3ee\" font-size=\"12\">{}</text><line x1=\"{}\" y1=\"40\" x2=\"{}\" y2=\"{}\" stroke=\"#2a2a26\" stroke-dasharray=\"4 4\"/>",
            x - 65, x, html_escape(a), x, x, height - 16
        ));
    }
    for (idx, step) in trace.iter().enumerate() {
        let ai = actors.iter().position(|a| a == &step.actor).unwrap_or(0);
        let x = 60 + ai * col_w + col_w / 2;
        let y = 66 + idx * 44;
        let fill = if idx + 1 == trace.len() {
            "#f43f5e"
        } else {
            "#34d399"
        };
        body.push_str(&format!(
            "<circle cx=\"{}\" cy=\"{}\" r=\"6\" fill=\"{}\"/><text x=\"16\" y=\"{}\" fill=\"#9e9b90\" font-size=\"11\">#{}</text><text x=\"{}\" y=\"{}\" fill=\"#f4f3ee\" font-size=\"11.5\">{}</text>",
            x, y, fill, y + 4, step.step, x + 12, y + 4, html_escape(&step.action)
        ));
    }
    format!(
        "<h2>Actor Interleaving Swimlane</h2><div class=\"svgbox\"><svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{}\" height=\"{}\" viewBox=\"0 0 {} {}\">{}</svg></div>",
        width, height, width, height, body
    )
}

fn format_state_inline(state: &std::collections::BTreeMap<String, i64>) -> String {
    state
        .iter()
        .map(|(k, v)| format!("{}={}", k, v))
        .collect::<Vec<_>>()
        .join(", ")
}

fn html_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
