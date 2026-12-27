//! 28 built-in deterministic self-tests and state-space + CDCL SAT benchmarks.

use std::time::Instant;

use crate::bv::check_bitvector;
use crate::import::{import_alloy_to_cx, import_tla_to_cx};
use crate::mcp::handle_mcp_request;
use crate::model::{check_model, check_model_with_symmetry, parse_model_spec};
use crate::report::{
    format_bv_json, format_model_json, format_scan_pr_comment, format_scan_sarif, render_model_html,
};
use crate::sat::{CdclSolver, SolveResult};
use crate::scan::scan_sources;
use crate::templates::{all_templates, find_template};

fn check(ok: bool, msg: &str) -> Result<(), String> {
    if ok {
        Ok(())
    } else {
        Err(msg.to_string())
    }
}

pub fn run_selftest() -> Result<usize, String> {
    type TestCase = (&'static str, fn() -> Result<(), String>);
    let cases: Vec<TestCase> = vec![
        ("01_cdcl_sat_basic_and_unsat_pigeonhole", t01_cdcl),
        ("02_bv_u32_offset_plus_len_wraparound", t02_u32_wrap),
        ("03_bv_u32_safe_subtraction_guard_verified", t03_u32_safe),
        ("04_bv_u64_block_mul_wraparound", t04_u64_mul_wrap),
        ("05_bv_u64_no_umul_overflow_verified", t05_u64_mul_safe),
        ("06_bv_u64_add_overflow_predicate", t06_u64_add_pred),
        ("07_bv_signed_i8_negation_min_corner", t07_signed_i8),
        ("08_bv_bitwise_mask_and_shift", t08_bitwise),
        ("09_bv_u16_general_var_mul_overflow", t09_var_mul),
        ("10_model_double_spend_shortest_4_steps", t10_double_spend),
        ("11_model_double_spend_fixed_verified", t11_double_spend_fix),
        ("12_model_oauth_refresh_logout_race", t12_oauth_race),
        ("13_model_fencing_token_split_brain", t13_fencing_lock),
        ("14_model_ab_ba_deadlock_2_steps", t14_deadlock),
        ("15_model_ordered_locks_verified", t15_ordered_locks),
        ("16_model_two_phase_commit_blocking", t16_2pc),
        ("17_model_domain_overflow_detected", t17_domain_overflow),
        ("18_model_tarjan_scc_livelock_lasso", t18_tarjan_livelock),
        ("19_model_all_8_templates_buggy_vs_fixed", t19_all_templates),
        ("20_scan_ab_ba_lock_cycle_cross_file", t20_scan_lock_cycle),
        ("21_scan_rust_sync_mutex_across_await", t21_scan_await_lock),
        ("22_scan_wrap_guard_with_cdcl_witness", t22_scan_wrap_guard),
        ("23_reports_json_sarif_pr_comment_and_html", t23_reports),
        ("24_mcp_jsonrpc_roundtrip", t24_mcp),
        ("25_import_tla_mutex_race_counterexample", t25_tla_import),
        ("26_import_alloy_state_machine_check", t26_alloy_import),
        (
            "27_symmetry_reduction_collapses_4_worker_pool",
            t27_symmetry_reduction,
        ),
        ("28_mcp_import_and_symmetry_roundtrip", t28_mcp_v11),
    ];

    for (name, f) in &cases {
        if let Err(e) = f() {
            return Err(format!("FAIL {}: {}", name, e));
        }
        println!("  [PASS] {}", name);
    }
    Ok(cases.len())
}

fn t01_cdcl() -> Result<(), String> {
    // PHP(3, 2): 3 pigeons into 2 holes -> UNSAT
    let mut s = CdclSolver::new();
    let p: Vec<[crate::sat::Lit; 2]> = (0..3).map(|_| [s.new_var(), s.new_var()]).collect();
    for row in &p {
        s.add_binary(row[0], row[1]);
    }
    for hole in [0usize, 1usize] {
        for i in 0..3 {
            for j in (i + 1)..3 {
                s.add_binary(p[i][hole].not(), p[j][hole].not());
            }
        }
    }
    check(
        matches!(s.solve(10_000), SolveResult::Unsat),
        "pigeonhole PHP(3,2) must be UNSAT",
    )
}

fn t02_u32_wrap() -> Result<(), String> {
    let r = check_bitvector(
        32,
        false,
        &[
            "buf_len == 4096".into(),
            "len > 0".into(),
            "offset + len <= buf_len".into(),
        ],
        "offset <= buf_len && len <= buf_len - offset",
    )?;
    check(
        r.verdict == "COUNTEREXAMPLE",
        "expected u32 wrap counterexample",
    )?;
    let off = r.assignment["offset"] as u32;
    let len = r.assignment["len"] as u32;
    check(
        len > 0 && off.wrapping_add(len) <= 4096 && off > 4096,
        "returned assignment must actually wrap past 2^32",
    )
}

fn t03_u32_safe() -> Result<(), String> {
    let r = check_bitvector(
        32,
        false,
        &[
            "buf_len == 4096".into(),
            "offset <= buf_len".into(),
            "len <= buf_len - offset".into(),
        ],
        "no_uadd_overflow(offset, len) && offset + len <= buf_len",
    )?;
    check(
        r.verdict == "VERIFIED",
        "safe subtraction guard must verify UNSAT",
    )
}

fn t04_u64_mul_wrap() -> Result<(), String> {
    // Classic 64-bit block_num * 0xfc00 wraparound past 0x100000 buffer bound.
    let r = check_bitvector(
        64,
        false,
        &["block_num > 0".into(), "block_num * 64512 < 1048576".into()],
        "no_umul_overflow(block_num, 64512)",
    )?;
    check(
        r.verdict == "COUNTEREXAMPLE",
        "expected u64 mul wrap counterexample",
    )?;
    let bn = r.assignment["block_num"];
    let (prod, ov) = bn.overflowing_mul(64512);
    check(
        ov && prod < 1_048_576,
        "u64 witness must genuinely overflow and satisfy bound",
    )
}

fn t05_u64_mul_safe() -> Result<(), String> {
    let r = check_bitvector(
        64,
        false,
        &["block_num <= 16".into()],
        "no_umul_overflow(block_num, 64512) && block_num * 64512 <= 1048576",
    )?;
    check(
        r.verdict == "VERIFIED",
        "bounded u64 multiply must verify UNSAT",
    )
}

fn t06_u64_add_pred() -> Result<(), String> {
    let r = check_bitvector(
        64,
        false,
        &["a >= 0xfffffffffffffff0".into(), "b == 32".into()],
        "no_uadd_overflow(a, b)",
    )?;
    check(r.verdict == "COUNTEREXAMPLE", "expected u64 add overflow")
}

fn t07_signed_i8() -> Result<(), String> {
    // Classic i8::MIN (-128): -x == x and x < 0 while -x < 0!
    let r = check_bitvector(8, true, &["x < 0".into()], "-x > 0")?;
    check(
        r.verdict == "COUNTEREXAMPLE",
        "expected i8::MIN negation counterexample",
    )?;
    check(
        r.assignment["x"] == 128,
        "counterexample for signed i8 must be 0x80 (-128)",
    )
}

fn t08_bitwise() -> Result<(), String> {
    let r = check_bitvector(
        16,
        false,
        &["(x & 15) == 0".into(), "x <= 256".into()],
        "((x >> 4) << 4) == x",
    )?;
    check(
        r.verdict == "VERIFIED",
        "aligned 16-bit shift roundtrip must verify",
    )
}

fn t09_var_mul() -> Result<(), String> {
    let r = check_bitvector(
        16,
        false,
        &["rows > 0 && cols > 0 && rows * cols <= 1024".into()],
        "no_umul_overflow(rows, cols)",
    )?;
    check(
        r.verdict == "COUNTEREXAMPLE",
        "expected 16-bit var*var overflow",
    )?;
    let rows = r.assignment["rows"] as u16;
    let cols = r.assignment["cols"] as u16;
    let (p, ov) = rows.overflowing_mul(cols);
    check(
        ov && p <= 1024,
        "16-bit var*var witness must genuinely overflow",
    )
}

fn t10_double_spend() -> Result<(), String> {
    let t = find_template("double-spend-toctou").unwrap();
    let spec = parse_model_spec(t.spec)?;
    let rep = check_model(&spec, 50_000, true);
    let v = rep.violation.as_ref().ok_or("expected violation")?;
    check(
        rep.verdict == "COUNTEREXAMPLE" && v.kind == "INVARIANT" && v.trace.len() == 5,
        "double-spend shortest trace must be 4 actions (5 states incl init)",
    )
}

fn t11_double_spend_fix() -> Result<(), String> {
    let t = find_template("double-spend-toctou").unwrap();
    let spec = parse_model_spec(t.fixed_spec)?;
    let rep = check_model(&spec, 50_000, true);
    check(
        rep.verdict == "VERIFIED",
        "atomic CAS double-spend fix must verify",
    )
}

fn t12_oauth_race() -> Result<(), String> {
    let t = find_template("oauth-refresh-race").unwrap();
    let rep = check_model(&parse_model_spec(t.spec)?, 50_000, true);
    check(
        rep.verdict == "COUNTEREXAMPLE",
        "oauth refresh race must fail",
    )
}

fn t13_fencing_lock() -> Result<(), String> {
    let t = find_template("fencing-token-lock").unwrap();
    let rep = check_model(&parse_model_spec(t.spec)?, 50_000, true);
    check(
        rep.verdict == "COUNTEREXAMPLE",
        "missing fencing token must fail",
    )
}

fn t14_deadlock() -> Result<(), String> {
    let t = find_template("ab-ba-deadlock").unwrap();
    let rep = check_model(&parse_model_spec(t.spec)?, 50_000, true);
    let v = rep.violation.as_ref().ok_or("expected deadlock")?;
    check(
        v.kind == "DEADLOCK" && v.trace.len() == 3,
        "AB-BA deadlock must trigger in exactly 2 steps",
    )
}

fn t15_ordered_locks() -> Result<(), String> {
    let t = find_template("ab-ba-deadlock").unwrap();
    let rep = check_model(&parse_model_spec(t.fixed_spec)?, 50_000, true);
    check(
        rep.verdict == "VERIFIED",
        "ordered locks must verify deadlock-free",
    )
}

fn t16_2pc() -> Result<(), String> {
    let t = find_template("two-phase-commit").unwrap();
    let rep = check_model(&parse_model_spec(t.spec)?, 50_000, true);
    check(
        rep.violation.as_ref().map(|v| v.kind.as_str()) == Some("DEADLOCK"),
        "2PC coordinator crash must produce DEADLOCK",
    )
}

fn t17_domain_overflow() -> Result<(), String> {
    let spec = parse_model_spec(
        "model dom { var x: 0..3 = 2 action inc when x <= 3 { x = x + 2; } terminal when x == 3 }",
    )?;
    let rep = check_model(&spec, 1000, true);
    check(
        rep.violation.as_ref().map(|v| v.kind.as_str()) == Some("DOMAIN_OVERFLOW"),
        "expected DOMAIN_OVERFLOW",
    )
}

fn t18_tarjan_livelock() -> Result<(), String> {
    let spec = parse_model_spec(
        r#"model livelock_retry {
          var turn: 0..1 = 0
          var settled: bool = 0
          action bounce_0 actor a when settled == 0 && turn == 0 { turn = 1; }
          action bounce_1 actor b when settled == 0 && turn == 1 { turn = 0; }
          action finish actor a when settled == 0 && turn == 0 { settled = 1; }
          terminal when settled == 1
          eventually always_settles: settled == 1
        }"#,
    )?;
    let rep = check_model(&spec, 10_000, true);
    check(
        rep.violation.as_ref().map(|v| v.kind.as_str()) == Some("LIVENESS"),
        "Tarjan SCC must detect infinite bounce_0 <-> bounce_1 livelock",
    )
}

fn t19_all_templates() -> Result<(), String> {
    for t in all_templates() {
        let bad = check_model(&parse_model_spec(t.spec)?, 50_000, true);
        let good = check_model(&parse_model_spec(t.fixed_spec)?, 50_000, true);
        if bad.verdict != "COUNTEREXAMPLE" {
            return Err(format!("template '{}' buggy spec did not fail", t.id));
        }
        if good.verdict != "VERIFIED" {
            return Err(format!("template '{}' fixed spec did not verify", t.id));
        }
    }
    Ok(())
}

fn t20_scan_lock_cycle() -> Result<(), String> {
    let f1 = "fn transfer() {\n  let _a = acct_a.lock();\n  let _b = acct_b.lock();\n}\n";
    let f2 = "fn reverse() {\n  let _b = acct_b.lock();\n  let _a = acct_a.lock();\n}\n";
    let rep = scan_sources(&[
        ("src/a.rs".into(), f1.into()),
        ("src/b.rs".into(), f2.into()),
    ]);
    check(
        rep.findings.iter().any(|f| f.rule_id == "CX-LOCK-CYCLE"),
        "expected cross-file CX-LOCK-CYCLE",
    )
}

fn t21_scan_await_lock() -> Result<(), String> {
    let code = "async fn handle() {\n  let g = state_mu.lock();\n  fetch_remote().await;\n}\n";
    let rep = scan_sources(&[("src/api.rs".into(), code.into())]);
    check(
        rep.findings.iter().any(|f| f.rule_id == "CX-AWAIT-LOCK"),
        "expected CX-AWAIT-LOCK",
    )
}

fn t22_scan_wrap_guard() -> Result<(), String> {
    let code = "fn read_buf(offset: u32, len: u32, buf_len: u32) {\n  if offset + len <= buf_len {\n    // copy\n  }\n}\n";
    let rep = scan_sources(&[("src/buf.rs".into(), code.into())]);
    let f = rep
        .findings
        .iter()
        .find(|f| f.rule_id == "CX-WRAP-GUARD")
        .ok_or("expected CX-WRAP-GUARD")?;
    check(
        f.witness
            .as_deref()
            .unwrap_or("")
            .contains("SAT counterexample"),
        "CX-WRAP-GUARD must include inline CDCL SAT counterexample witness",
    )
}

fn t23_reports() -> Result<(), String> {
    let t = find_template("double-spend-toctou").unwrap();
    let mrep = check_model(&parse_model_spec(t.spec)?, 10_000, true);
    let mj = format_model_json(&mrep);
    let html = render_model_html(&mrep);
    let bv = check_bitvector(
        32,
        false,
        &["a + b <= 64".into(), "b > 0".into()],
        "a <= 64",
    )?;
    let bj = format_bv_json(&bv);
    let srep = scan_sources(&[(
        "src/x.rs".into(),
        "fn f() { if offset + len <= buf_len {} }\n".into(),
    )]);
    let sarif = format_scan_sarif(&srep, "1.0.0");
    let pr = format_scan_pr_comment(&srep);
    check(
        mj.contains("\"COUNTEREXAMPLE\"")
            && html.contains("Actor Interleaving Swimlane")
            && bj.contains("\"assignment\"")
            && sarif.contains("sarif-2.1.0.json")
            && pr.contains("<!-- counterex-pr-comment -->"),
        "all report formats must render validly",
    )
}

fn t24_mcp() -> Result<(), String> {
    let r1 = handle_mcp_request(r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#)
        .ok_or("missing init resp")?;
    let r2 = handle_mcp_request(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#)
        .ok_or("missing list resp")?;
    let r3 = handle_mcp_request(
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"counterex_overflow","arguments":{"width":32,"assume":"len > 0 && offset + len <= 4096","assert":"offset <= 4096"}}}"#,
    )
    .ok_or("missing call resp")?;
    check(
        r1.contains("serverInfo")
            && r2.contains("counterex_overflow")
            && r3.contains("COUNTEREXAMPLE"),
        "MCP roundtrip failed",
    )
}

fn t25_tla_import() -> Result<(), String> {
    let tla = r#"
---- MODULE BrokenLock ----
VARIABLES a_in, b_in, lock

TypeOK ==
  /\ a_in \in 0..1
  /\ b_in \in 0..1
  /\ lock \in 0..1

Init ==
  /\ a_in = 0
  /\ b_in = 0
  /\ lock = 0

A_Enter ==
  /\ a_in = 0
  /\ lock = 0
  /\ a_in' = 1
  /\ lock' = 0
  /\ UNCHANGED <<b_in>>

B_Enter ==
  /\ b_in = 0
  /\ lock = 0
  /\ b_in' = 1
  /\ lock' = 0
  /\ UNCHANGED <<a_in>>

Next == A_Enter \/ B_Enter

InvMutualExclusion == ~(a_in = 1 /\ b_in = 1)
====
"#;
    let cx = import_tla_to_cx(tla)?;
    let spec = parse_model_spec(&cx)?;
    let rep = check_model(&spec, 10_000, false);
    check(
        rep.verdict == "COUNTEREXAMPLE"
            && rep
                .violation
                .as_ref()
                .map(|v| v.property == "InvMutualExclusion")
                .unwrap_or(false),
        "TLA+ broken mutex import must yield COUNTEREXAMPLE on InvMutualExclusion",
    )
}

fn t26_alloy_import() -> Result<(), String> {
    let als = r#"
module transfer_race
// domain: balance 0..10
// domain: spent 0..10
sig State {
  balance: Int,
  spent: Int
}
pred init {
  balance = 5
  spent = 0
}
pred withdraw {
  balance >= 3
  balance' = balance - 3
  spent' = spent + 3
}
pred double_spend {
  balance >= 3
  balance' = balance
  spent' = spent + 3
}
assert no_overspend {
  spent <= 5
}
"#;
    let cx = import_alloy_to_cx(als)?;
    let spec = parse_model_spec(&cx)?;
    let rep = check_model(&spec, 10_000, false);
    check(
        rep.verdict == "COUNTEREXAMPLE"
            && rep
                .violation
                .as_ref()
                .map(|v| v.property == "no_overspend")
                .unwrap_or(false),
        "Alloy overspend import must produce COUNTEREXAMPLE",
    )
}

fn t27_symmetry_reduction() -> Result<(), String> {
    let spec_src = r#"model symmetric_pool {
      var w1: 0..5 = 0
      var w2: 0..5 = 0
      var w3: 0..5 = 0
      var w4: 0..5 = 0
      action inc1 actor w1 when w1 < 5 { w1 = w1 + 1; }
      action inc2 actor w2 when w2 < 5 { w2 = w2 + 1; }
      action inc3 actor w3 when w3 < 5 { w3 = w3 + 1; }
      action inc4 actor w4 when w4 < 5 { w4 = w4 + 1; }
      terminal when w1 == 5 && w2 == 5 && w3 == 5 && w4 == 5
      invariant sum_ok: w1 + w2 + w3 + w4 <= 20
    }"#;
    let spec = parse_model_spec(spec_src)?;
    let full = check_model_with_symmetry(&spec, 50_000, true, false);
    let sym = check_model_with_symmetry(&spec, 50_000, true, true);
    // Full state space is 6^4 = 1296; unordered multiset C(6+4-1, 4) = 126 (>10x reduction).
    check(
        full.verdict == "VERIFIED"
            && sym.verdict == "VERIFIED"
            && full.states_explored == 1296
            && sym.states_explored == 126
            && sym.symmetry_groups == 1,
        &format!(
            "symmetry reduction mismatch: full={} sym={} groups={}",
            full.states_explored, sym.states_explored, sym.symmetry_groups
        ),
    )?;
    // Declarative symmetry block syntax also works and still catches invariant violations.
    let buggy = parse_model_spec(
        r#"model sym_bug {
          var a1: 0..3 = 0
          var a2: 0..3 = 0
          var a3: 0..3 = 0
          symmetry pool { a1, a2, a3 }
          action s1 actor a1 when a1 < 3 { a1 = a1 + 1; }
          action s2 actor a2 when a2 < 3 { a2 = a2 + 1; }
          action s3 actor a3 when a3 < 3 { a3 = a3 + 1; }
          invariant cap: a1 + a2 + a3 <= 4
        }"#,
    )?;
    let brep = check_model(&buggy, 10_000, false);
    check(
        brep.verdict == "COUNTEREXAMPLE" && brep.symmetry_groups == 1,
        "declarative symmetry block must preserve counterexample detection",
    )
}

fn t28_mcp_v11() -> Result<(), String> {
    let r1 = handle_mcp_request(
        r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"counterex_import","arguments":{"spec":"---- MODULE M ----\nVARIABLES x\nInit == x = 0\nInc == x < 2 /\\ x' = x + 1\nNext == Inc\nInv == x <= 2\n===="}}}"#,
    )
    .ok_or("no import resp")?;
    let r2 = handle_mcp_request(
        r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"counterex_check","arguments":{"symmetry":true,"spec":"model p { var w1: 0..3 = 0 var w2: 0..3 = 0 action a1 actor w1 when w1 < 3 { w1 = w1 + 1; } action a2 actor w2 when w2 < 3 { w2 = w2 + 1; } terminal when w1 == 3 && w2 == 3 invariant ok: w1 + w2 <= 6 }"}}}"#,
    )
    .ok_or("no sym check resp")?;
    check(
        r1.contains("model M") && r2.contains("VERIFIED") && r2.contains("symmetry_groups=1"),
        "MCP counterex_import and symmetry counterex_check roundtrip failed",
    )
}

pub fn run_bench() -> Result<(), String> {
    // 1. BFS state-space throughput on a 4-counter concurrent protocol (~65,536 states).
    let bench_spec = parse_model_spec(
        r#"model four_worker_pipeline {
          var w1: 0..15 = 0
          var w2: 0..15 = 0
          var w3: 0..15 = 0
          var w4: 0..15 = 0
          action step1 actor worker1 when w1 < 15 { w1 = w1 + 1; }
          action step2 actor worker2 when w2 < 15 { w2 = w2 + 1; }
          action step3 actor worker3 when w3 < 15 { w3 = w3 + 1; }
          action step4 actor worker4 when w4 < 15 { w4 = w4 + 1; }
          terminal when w1 == 15 && w2 == 15 && w3 == 15 && w4 == 15
          invariant total_bound: w1 + w2 + w3 + w4 <= 60
        }"#,
    )?;
    let rep = check_model(&bench_spec, 100_000, true);
    let rate = rep.states_explored as f64 / (rep.elapsed_ms / 1000.0).max(1e-6);

    // 2. 64-bit CDCL SAT bitvector wraparound proof & counterexample suite (10 solves).
    let t0 = Instant::now();
    let mut total_clauses = 0usize;
    for _ in 0..5 {
        let r_sat = check_bitvector(
            64,
            false,
            &["block_num > 0".into(), "block_num * 64512 < 1048576".into()],
            "no_umul_overflow(block_num, 64512)",
        )?;
        let r_unsat = check_bitvector(
            64,
            false,
            &["offset <= 4096".into(), "len <= 4096 - offset".into()],
            "no_uadd_overflow(offset, len) && offset + len <= 4096",
        )?;
        total_clauses += r_sat.sat_clauses + r_unsat.sat_clauses;
    }
    let bv_ms = t0.elapsed().as_secs_f64() * 1000.0;

    println!("counterex bench:");
    println!(
        "  bfs model check: {} states, {} transitions in {:.2} ms ({:.0} states/sec, verdict={})",
        rep.states_explored, rep.transitions_explored, rep.elapsed_ms, rate, rep.verdict
    );
    println!(
        "  cdcl bitvector (10x u64 SAT/UNSAT proofs, {} total clauses): {:.2} ms ({:.2} ms/proof)",
        total_clauses,
        bv_ms,
        bv_ms / 10.0
    );
    Ok(())
}
