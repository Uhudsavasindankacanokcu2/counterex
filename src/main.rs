use std::env;
use std::fs;
use std::io::{self, Read};
use std::process;

use counterex::bv::check_bitvector;
use counterex::import::auto_translate_spec;
use counterex::mcp::serve_stdio;
use counterex::model::{check_model, check_model_with_symmetry, parse_model_spec};
use counterex::report::{
    format_bv_json, format_bv_text, format_model_json, format_model_text, format_scan_json,
    format_scan_pr_comment, format_scan_sarif, format_scan_text, render_model_html,
};
use counterex::scan::{scan_paths, Severity};
use counterex::selftest::{run_bench, run_selftest};
use counterex::templates::{all_templates, find_template};

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn print_help() {
    println!(
        "counterex {VERSION} - Finite-state model checker, CDCL bitvector overflow prover, and AB-BA lock-cycle scanner

USAGE:
  counterex <COMMAND> [ARGS]

COMMANDS:
  check <SPEC.cx|FILE.tla|FILE.als|TEMPLATE|-> [--max-states 200000] [--symmetry] [--no-deadlock] [--json]
                        Exhaustively explore all reachable states via BFS + Tarjan SCC liveness
  import <FILE.tla|FILE.als|-> [-o OUT.cx]
                        Translate a TLA+/PlusCal or Alloy finite-state specification into .cx IR
  overflow --assert <EXPR> [--assume <EXPR>...] [--width 8|16|32|64] [--signed] [--json]
                        Bit-blast modular integer formula to CDCL SAT to prove safe or emit exact counterexample
  scan <PATH...> [--fail-on low|medium|high|critical] [--format text|json|sarif] [--comment-body]
                        Scan Rust, Go, C, TS, and Python code for AB-BA lock cycles, async locks, and wrapping guards
  templates [--show <ID>] [--fixed] [--verify-all]
                        List, print, or verify all 8 built-in real-world concurrency and security specs
  html <SPEC.cx|FILE.tla|FILE.als|TEMPLATE> [-o counterex-report.html] [--max-states 200000]
                        Emit a zero-CDN dark-mode HTML Actor Swimlane & Counterexample report
  mcp                   Run stdio JSON-RPC 2.0 MCP server
  selftest              Run 28 built-in deterministic verification tests
  bench                 Run BFS state-space and 64-bit CDCL SAT theorem-proving benchmarks

FLAGS:
  -h, --help            Print help
  -V, --version         Print version"
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args[0] == "-h" || args[0] == "--help" {
        print_help();
        return;
    }
    if args[0] == "-V" || args[0] == "--version" || args[0] == "version" {
        println!("counterex {}", VERSION);
        return;
    }
    let cmd = args[0].as_str();
    let rest = &args[1..];
    if rest.iter().any(|a| a == "-h" || a == "--help") {
        print_help();
        return;
    }

    let code = match cmd {
        "check" => cmd_check(rest),
        "import" => cmd_import(rest),
        "overflow" => cmd_overflow(rest),
        "scan" => cmd_scan(rest),
        "templates" => cmd_templates(rest),
        "html" => cmd_html(rest),
        "mcp" => match serve_stdio() {
            Ok(()) => 0,
            Err(e) => {
                eprintln!("mcp error: {}", e);
                1
            }
        },
        "selftest" => {
            println!("Running counterex {} self-tests...", VERSION);
            match run_selftest() {
                Ok(n) => {
                    println!("All {}/{} self-tests passed.", n, n);
                    0
                }
                Err(e) => {
                    eprintln!("{}", e);
                    1
                }
            }
        }
        "bench" => match run_bench() {
            Ok(()) => 0,
            Err(e) => {
                eprintln!("bench error: {}", e);
                1
            }
        },
        other => {
            eprintln!("unknown command: {} (run `counterex --help`)", other);
            2
        }
    };
    process::exit(code);
}

fn load_spec_input(target: &str) -> Result<String, String> {
    if target == "-" {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("stdin read error: {}", e))?;
        return auto_translate_spec("stdin", &buf);
    }
    if let Some(t) = find_template(target) {
        return Ok(t.spec.to_string());
    }
    let raw = fs::read_to_string(target).map_err(|e| format!("read {}: {}", target, e))?;
    auto_translate_spec(target, &raw)
}

fn cmd_import(args: &[String]) -> i32 {
    let mut target: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" if i + 1 < args.len() => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            other if target.is_none() => {
                target = Some(other.to_string());
                i += 1;
            }
            _ => i += 1,
        }
    }
    let Some(t) = target else {
        eprintln!("usage: counterex import <FILE.tla|FILE.als|-> [-o OUT.cx]");
        return 2;
    };
    let cx = match load_spec_input(&t) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("import error: {}", e);
            return 1;
        }
    };
    if let Some(op) = out_path {
        if let Err(e) = fs::write(&op, &cx) {
            eprintln!("write {}: {}", op, e);
            return 1;
        }
        println!("Wrote translated .cx model to {} ({} bytes).", op, cx.len());
    } else {
        print!("{}", cx);
    }
    0
}

fn cmd_check(args: &[String]) -> i32 {
    let mut target: Option<String> = None;
    let mut max_states = 200_000usize;
    let mut check_deadlock = true;
    let mut auto_symmetry = false;
    let mut as_json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--max-states" if i + 1 < args.len() => {
                max_states = args[i + 1].parse().unwrap_or(200_000);
                i += 2;
            }
            "--no-deadlock" => {
                check_deadlock = false;
                i += 1;
            }
            "--symmetry" => {
                auto_symmetry = true;
                i += 1;
            }
            "--json" => {
                as_json = true;
                i += 1;
            }
            other if target.is_none() => {
                target = Some(other.to_string());
                i += 1;
            }
            _ => i += 1,
        }
    }
    let Some(t) = target else {
        eprintln!("usage: counterex check <SPEC.cx|FILE.tla|FILE.als|TEMPLATE|->");
        return 2;
    };
    let text = match load_spec_input(&t) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {}", e);
            return 1;
        }
    };
    let spec = match parse_model_spec(&text) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("parse error: {}", e);
            return 2;
        }
    };
    let rep = check_model_with_symmetry(&spec, max_states, check_deadlock, auto_symmetry);
    if as_json {
        print!("{}", format_model_json(&rep));
    } else {
        print!("{}", format_model_text(&rep));
    }
    if rep.verdict == "COUNTEREXAMPLE" {
        1
    } else {
        0
    }
}

fn cmd_overflow(args: &[String]) -> i32 {
    let mut width = 64u32;
    let mut signed = false;
    let mut assumptions: Vec<String> = Vec::new();
    let mut assertion: Option<String> = None;
    let mut as_json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--width" | "-w" if i + 1 < args.len() => {
                width = args[i + 1].parse().unwrap_or(64);
                i += 2;
            }
            "--signed" => {
                signed = true;
                i += 1;
            }
            "--assume" | "-a" if i + 1 < args.len() => {
                assumptions.push(args[i + 1].clone());
                i += 2;
            }
            "--assert" | "-p" if i + 1 < args.len() => {
                assertion = Some(args[i + 1].clone());
                i += 2;
            }
            "--json" => {
                as_json = true;
                i += 1;
            }
            other if assertion.is_none() => {
                assertion = Some(other.to_string());
                i += 1;
            }
            _ => i += 1,
        }
    }
    let Some(prop) = assertion else {
        eprintln!("usage: counterex overflow --assert <EXPR> [--assume <EXPR>] [--width 64]");
        return 2;
    };
    match check_bitvector(width, signed, &assumptions, &prop) {
        Ok(res) => {
            if as_json {
                print!("{}", format_bv_json(&res));
            } else {
                print!("{}", format_bv_text(&res));
            }
            if res.verdict == "COUNTEREXAMPLE" {
                1
            } else {
                0
            }
        }
        Err(e) => {
            eprintln!("error: {}", e);
            2
        }
    }
}

fn cmd_scan(args: &[String]) -> i32 {
    let mut paths = Vec::new();
    let mut fail_on: Option<Severity> = None;
    let mut format = "text".to_string();
    let mut comment_body = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--fail-on" if i + 1 < args.len() => {
                fail_on = Severity::parse(&args[i + 1]);
                if fail_on.is_none() {
                    eprintln!("invalid --fail-on severity: {}", args[i + 1]);
                    return 2;
                }
                i += 2;
            }
            "--format" | "-f" if i + 1 < args.len() => {
                format = args[i + 1].to_ascii_lowercase();
                i += 2;
            }
            "--json" => {
                format = "json".to_string();
                i += 1;
            }
            "--sarif" => {
                format = "sarif".to_string();
                i += 1;
            }
            "--comment-body" => {
                comment_body = true;
                i += 1;
            }
            other => {
                paths.push(other.to_string());
                i += 1;
            }
        }
    }
    if paths.is_empty() {
        paths.push(".".to_string());
    }
    let rep = match scan_paths(&paths) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {}", e);
            return 1;
        }
    };
    if comment_body {
        print!("{}", format_scan_pr_comment(&rep));
    } else {
        match format.as_str() {
            "json" => print!("{}", format_scan_json(&rep)),
            "sarif" => print!("{}", format_scan_sarif(&rep, VERSION)),
            _ => print!("{}", format_scan_text(&rep)),
        }
    }
    if let Some(min) = fail_on {
        if rep.exceeds(min) {
            return 1;
        }
    }
    0
}

fn cmd_templates(args: &[String]) -> i32 {
    let mut show: Option<String> = None;
    let mut fixed = false;
    let mut verify_all = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--show" if i + 1 < args.len() => {
                show = Some(args[i + 1].clone());
                i += 2;
            }
            "--fixed" => {
                fixed = true;
                i += 1;
            }
            "--verify-all" => {
                verify_all = true;
                i += 1;
            }
            other if show.is_none() => {
                show = Some(other.to_string());
                i += 1;
            }
            _ => i += 1,
        }
    }

    if verify_all {
        for t in all_templates() {
            let bad = parse_model_spec(t.spec).map(|s| check_model(&s, 50_000, true));
            let good = parse_model_spec(t.fixed_spec).map(|s| check_model(&s, 50_000, true));
            match (bad, good) {
                (Ok(b), Ok(g)) => {
                    println!(
                        "  {:<22} buggy={:<14} ({:>3} states)  fixed={:<8} ({:>3} states)",
                        t.id, b.verdict, b.states_explored, g.verdict, g.states_explored
                    );
                }
                _ => {
                    eprintln!("failed verifying template {}", t.id);
                    return 1;
                }
            }
        }
        return 0;
    }

    if let Some(id) = show {
        let Some(t) = find_template(&id) else {
            eprintln!("unknown template: {}", id);
            return 1;
        };
        println!("{}", if fixed { t.fixed_spec } else { t.spec });
        return 0;
    }

    println!("Built-in counterex templates (run `counterex check <id>` or `counterex templates --verify-all`):");
    for t in all_templates() {
        println!("  {:<22} [{:<13}] {}", t.id, t.category, t.summary);
    }
    0
}

fn cmd_html(args: &[String]) -> i32 {
    let mut target: Option<String> = None;
    let mut out_path = "counterex-report.html".to_string();
    let mut max_states = 200_000usize;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--out" if i + 1 < args.len() => {
                out_path = args[i + 1].clone();
                i += 2;
            }
            "--max-states" if i + 1 < args.len() => {
                max_states = args[i + 1].parse().unwrap_or(200_000);
                i += 2;
            }
            other if target.is_none() => {
                target = Some(other.to_string());
                i += 1;
            }
            _ => i += 1,
        }
    }
    let Some(t) = target else {
        eprintln!("usage: counterex html <SPEC.cx|TEMPLATE> [-o counterex-report.html]");
        return 2;
    };
    let text = match load_spec_input(&t) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {}", e);
            return 1;
        }
    };
    let spec = match parse_model_spec(&text) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("parse error: {}", e);
            return 2;
        }
    };
    let rep = check_model(&spec, max_states, true);
    let html = render_model_html(&rep);
    if let Err(e) = fs::write(&out_path, &html) {
        eprintln!("write {}: {}", out_path, e);
        return 1;
    }
    println!(
        "Wrote offline swimlane report to {} ({} bytes).",
        out_path,
        html.len()
    );
    0
}
