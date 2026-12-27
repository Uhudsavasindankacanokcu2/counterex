pub mod bv;
pub mod import;
pub mod json;
pub mod mcp;
pub mod model;
pub mod report;
pub mod sat;
pub mod scan;
pub mod selftest;
pub mod templates;

#[cfg(test)]
mod tests {
    #[test]
    fn selftest_suite_passes() {
        let count = crate::selftest::run_selftest().expect("counterex selftest failed");
        assert_eq!(count, 28);
    }
}
