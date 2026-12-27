//! Stdio JSON-RPC 2.0 Model Context Protocol (MCP) server for counterex.

use std::fs;
use std::io::{self, BufRead, Write};

use crate::bv::check_bitvector;
use crate::import::auto_translate_spec;
use crate::json::{escape_json, parse_json, JsonVal};
use crate::model::{check_model_with_symmetry, parse_model_spec};
use crate::report::{format_bv_text, format_model_text, format_scan_text};
use crate::scan::{scan_paths, scan_sources};
use crate::templates::{all_templates, find_template};

pub fn serve_stdio() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let raw = line.map_err(|e| format!("stdin read error: {}", e))?;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(resp) = handle_mcp_request(trimmed) {
            writeln!(out, "{}", resp).map_err(|e| format!("stdout write error: {}", e))?;
            out.flush().map_err(|e| format!("flush error: {}", e))?;
        }
    }
    Ok(())
}

pub fn handle_mcp_request(line: &str) -> Option<String> {
    let req = parse_json(line).ok()?;
    let method = req.get("method").and_then(|v| v.as_str()).unwrap_or("");
    let id_json = match req.get("id") {
        Some(JsonVal::Str(s)) => escape_json(s),
        Some(JsonVal::Num(n)) => format!("{}", *n as i64),
        _ => {
            if method.starts_with("notifications/") {
                return None;
            }
            "null".to_string()
        }
    };

    match method {
        "initialize" => Some(format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"counterex\",\"version\":\"{}\"}}}}}}",
            id_json,
            env!("CARGO_PKG_VERSION")
        )),
        "notifications/initialized" => None,
        "tools/list" => Some(format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"tools\":[{{\"name\":\"counterex_overflow\",\"description\":\"Prove or find a bit-exact CDCL SAT counterexample for modular integer overflow and bounds checks over u8/u16/u32/u64 or i8/i16/i32/i64.\",\"inputSchema\":{{\"type\":\"object\",\"properties\":{{\"width\":{{\"type\":\"integer\"}},\"signed\":{{\"type\":\"boolean\"}},\"assume\":{{\"type\":\"string\"}},\"assert\":{{\"type\":\"string\"}}}},\"required\":[\"assert\"]}}}},{{\"name\":\"counterex_check\",\"description\":\"Exhaustively model-check a .cx, TLA+/PlusCal (.tla), or Alloy (.als) concurrent state machine via BFS, optional symmetry reduction, and Tarjan SCC liveness.\",\"inputSchema\":{{\"type\":\"object\",\"properties\":{{\"path\":{{\"type\":\"string\"}},\"spec\":{{\"type\":\"string\"}},\"max_states\":{{\"type\":\"integer\"}},\"symmetry\":{{\"type\":\"boolean\"}}}}}}}},{{\"name\":\"counterex_import\",\"description\":\"Translate a TLA+/PlusCal or Alloy finite-state specification into .cx model IR.\",\"inputSchema\":{{\"type\":\"object\",\"properties\":{{\"path\":{{\"type\":\"string\"}},\"spec\":{{\"type\":\"string\"}}}}}}}},{{\"name\":\"counterex_scan\",\"description\":\"Scan Rust, Go, C, TS, or Python source code for AB-BA mutex lock cycles, synchronous mutex holds across .await, and wrapping bounds guards with CDCL witnesses.\",\"inputSchema\":{{\"type\":\"object\",\"properties\":{{\"path\":{{\"type\":\"string\"}},\"code\":{{\"type\":\"string\"}},\"filename\":{{\"type\":\"string\"}}}}}}}},{{\"name\":\"counterex_templates\",\"description\":\"List or inspect built-in real-world concurrency and security counterexample templates (e.g. double-spend-toctou, oauth-refresh-race, fencing-token-lock).\",\"inputSchema\":{{\"type\":\"object\",\"properties\":{{\"name\":{{\"type\":\"string\"}}}}}}}}]}}}}",
            id_json
        )),
        "tools/call" => {
            let params = req.get("params");
            let tool = params
                .and_then(|p| p.get("name"))
                .and_then(|n| n.as_str())
                .unwrap_or("");
            let args = params.and_then(|p| p.get("arguments"));
            match dispatch_tool(tool, args) {
                Ok(text) => Some(format!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"content\":[{{\"type\":\"text\",\"text\":{}}}]}}}}",
                    id_json,
                    escape_json(&text)
                )),
                Err(err) => Some(format!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"isError\":true,\"content\":[{{\"type\":\"text\",\"text\":{}}}]}}}}",
                    id_json,
                    escape_json(&err)
                )),
            }
        }
        _ => Some(format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"error\":{{\"code\":-32601,\"message\":\"method not found\"}}}}",
            id_json
        )),
    }
}

fn dispatch_tool(name: &str, args: Option<&JsonVal>) -> Result<String, String> {
    match name {
        "counterex_overflow" => {
            let width = args
                .and_then(|a| a.get("width"))
                .and_then(|v| v.as_i64())
                .unwrap_or(64) as u32;
            let signed = args
                .and_then(|a| a.get("signed"))
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            let assume = args
                .and_then(|a| a.get("assume"))
                .and_then(|v| v.as_str())
                .map(|s| vec![s.to_string()])
                .unwrap_or_default();
            let assertion = args
                .and_then(|a| a.get("assert"))
                .and_then(|v| v.as_str())
                .ok_or_else(|| "counterex_overflow requires 'assert'".to_string())?;
            let res = check_bitvector(width, signed, &assume, assertion)?;
            Ok(format_bv_text(&res))
        }
        "counterex_check" => {
            let max_states = args
                .and_then(|a| a.get("max_states"))
                .and_then(|v| v.as_i64())
                .unwrap_or(200_000)
                .clamp(100, 2_000_000) as usize;
            let symmetry = args
                .and_then(|a| a.get("symmetry"))
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            let (hint, raw_text) =
                if let Some(s) = args.and_then(|a| a.get("spec")).and_then(|v| v.as_str()) {
                    ("inline", s.to_string())
                } else if let Some(p) = args.and_then(|a| a.get("path")).and_then(|v| v.as_str()) {
                    let body = fs::read_to_string(p).map_err(|e| format!("read {}: {}", p, e))?;
                    (p, body)
                } else {
                    return Err("counterex_check requires 'spec' or 'path'".to_string());
                };
            let cx_text = auto_translate_spec(hint, &raw_text)?;
            let spec = parse_model_spec(&cx_text)?;
            let rep = check_model_with_symmetry(&spec, max_states, true, symmetry);
            Ok(format_model_text(&rep))
        }
        "counterex_import" => {
            let (hint, raw_text) =
                if let Some(s) = args.and_then(|a| a.get("spec")).and_then(|v| v.as_str()) {
                    ("inline", s.to_string())
                } else if let Some(p) = args.and_then(|a| a.get("path")).and_then(|v| v.as_str()) {
                    let body = fs::read_to_string(p).map_err(|e| format!("read {}: {}", p, e))?;
                    (p, body)
                } else {
                    return Err("counterex_import requires 'spec' or 'path'".to_string());
                };
            auto_translate_spec(hint, &raw_text)
        }
        "counterex_scan" => {
            if let Some(code) = args.and_then(|a| a.get("code")).and_then(|v| v.as_str()) {
                let fname = args
                    .and_then(|a| a.get("filename"))
                    .and_then(|v| v.as_str())
                    .unwrap_or("inline.rs");
                let rep = scan_sources(&[(fname.to_string(), code.to_string())]);
                return Ok(format_scan_text(&rep));
            }
            let path = args
                .and_then(|a| a.get("path"))
                .and_then(|v| v.as_str())
                .unwrap_or(".");
            let rep = scan_paths(&[path.to_string()])?;
            Ok(format_scan_text(&rep))
        }
        "counterex_templates" => {
            if let Some(tid) = args.and_then(|a| a.get("name")).and_then(|v| v.as_str()) {
                let t = find_template(tid).ok_or_else(|| format!("unknown template '{}'", tid))?;
                return Ok(format!(
                    "# {} ({})\n# {}\n\n{}\n",
                    t.id, t.category, t.summary, t.spec
                ));
            }
            let mut out = String::from("Built-in counterex templates:\n");
            for t in all_templates() {
                out.push_str(&format!("  {:<22} [{}] {}\n", t.id, t.category, t.summary));
            }
            Ok(out)
        }
        other => Err(format!("unknown tool '{}'", other)),
    }
}
