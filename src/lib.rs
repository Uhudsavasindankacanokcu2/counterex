pub mod bv;
pub mod import;
pub mod json;
#[cfg(not(target_arch = "wasm32"))]
pub mod mcp;
pub mod model;
pub mod report;
pub mod sat;
pub mod scan;
#[cfg(not(target_arch = "wasm32"))]
pub mod selftest;
pub mod templates;
#[cfg(target_arch = "wasm32")]
pub mod wasm;

#[cfg(test)]
mod tests {
    #[test]
    fn selftest_suite_passes() {
        let count = crate::selftest::run_selftest().expect("counterex selftest failed");
        assert_eq!(count, 28);
    }
}
