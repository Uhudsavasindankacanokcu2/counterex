//! Zero-dependency C-ABI WebAssembly bindings for the live browser counterex Studio (`docs/counterex.wasm`).

use std::cell::RefCell;

use crate::bv::check_bitvector;
use crate::import::auto_translate_spec;
use crate::model::{check_model_with_symmetry, parse_model_spec};
use crate::report::{format_bv_json, format_model_json};
use crate::templates::find_template;

thread_local! {
    static INPUT_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static OUTPUT_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[no_mangle]
pub extern "C" fn counterex_alloc_input(len: usize) -> *mut u8 {
    INPUT_BUF.with(|cell| {
        let mut v = cell.borrow_mut();
        v.clear();
        v.resize(len, 0);
        v.as_mut_ptr()
    })
}

#[no_mangle]
pub extern "C" fn counterex_result_ptr() -> *const u8 {
    OUTPUT_BUF.with(|cell| cell.borrow().as_ptr())
}

#[no_mangle]
pub extern "C" fn counterex_result_len() -> usize {
    OUTPUT_BUF.with(|cell| cell.borrow().len())
}

fn read_input_str() -> String {
    INPUT_BUF.with(|cell| String::from_utf8_lossy(&cell.borrow()).into_owned())
}

fn store_output(bytes: Vec<u8>) -> i32 {
    OUTPUT_BUF.with(|cell| {
        *cell.borrow_mut() = bytes;
    });
    0
}

fn store_error(msg: String) -> i32 {
    OUTPUT_BUF.with(|cell| {
        *cell.borrow_mut() = msg.into_bytes();
    });
    1
}

/// Input format: `<assume_expr>\n|||\n<assert_expr>` (assume may be empty).
#[no_mangle]
pub extern "C" fn counterex_wasm_overflow_json(width: u32, signed: u32) -> i32 {
    let raw = read_input_str();
    let (assume_raw, assert_raw) = match raw.split_once("|||") {
        Some((a, b)) => (a.trim(), b.trim()),
        None => ("", raw.trim()),
    };
    let assumptions: Vec<String> = if assume_raw.is_empty() {
        Vec::new()
    } else {
        assume_raw
            .lines()
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty())
            .collect()
    };
    match check_bitvector(width, signed != 0, &assumptions, assert_raw) {
        Ok(res) => store_output(format_bv_json(&res).into_bytes()),
        Err(e) => store_error(e),
    }
}

/// Auto-translate `.cx` / `.tla` / `.als` and run BFS model checking with optional symmetry reduction.
#[no_mangle]
pub extern "C" fn counterex_wasm_check_json(symmetry: u32) -> i32 {
    let raw = read_input_str();
    let cx = match auto_translate_spec("inline", &raw) {
        Ok(s) => s,
        Err(e) => return store_error(e),
    };
    let spec = match parse_model_spec(&cx) {
        Ok(s) => s,
        Err(e) => return store_error(e),
    };
    let rep = check_model_with_symmetry(&spec, 200_000, true, symmetry != 0);
    store_output(format_model_json(&rep).into_bytes())
}

#[no_mangle]
pub extern "C" fn counterex_wasm_template() -> i32 {
    let raw = read_input_str();
    let (id, want_fixed) = match raw.strip_suffix(":fixed") {
        Some(base) => (base, true),
        None => (raw.as_str(), false),
    };
    match find_template(id) {
        Some(t) => {
            let body = if want_fixed { t.fixed_spec } else { t.spec };
            store_output(body.as_bytes().to_vec())
        }
        None => store_error(format!("unknown template '{}'", raw)),
    }
}
