# Changelog

## v1.1.0

- Added TLA+/PlusCal (`.tla`) and Alloy (`.als`) finite-state subset importer (`counterex import`, `counterex_import` MCP, and automatic `.tla`/`.als` translation inside `counterex check` and `counterex html`).
- Added homogeneous actor-pool symmetry reduction (`--symmetry` auto-detection, declarative `symmetry <name> { p1, p2, ... }` syntax, and `symmetry: true` MCP parameter) collapsing `N!` symmetric state permutations (e.g., `1,296 -> 126` states for a 4-worker pool) with identical safety verdicts.
- Expanded built-in self-test suite from 24 to 28 deterministic tests.

## v1.0.0

- Implemented clean-room 2-watched-literal CDCL SAT solver (`src/sat.rs`) with 1-UIP conflict learning, non-chronological backjumping, phase saving, and Luby restarts.
- Implemented bit-exact modular integer & bitvector theorem prover (`counterex overflow`) over `u8`/`u16`/`u32`/`u64` and signed `i8`/`i16`/`i32`/`i64` with `no_uadd_overflow` and `no_umul_overflow` predicates.
- Implemented exhaustive BFS finite-state & multi-actor interleaving model checker (`counterex check`) with guaranteed shortest counterexample trace reconstruction and Tarjan SCC livelock/lasso cycle detection.
- Added 8 runnable real-world concurrency and security templates (`counterex templates`), static cross-function AB-BA lock-cycle & wrapping bounds scanner with inline CDCL witnesses (`counterex scan`), zero-CDN HTML Actor Swimlane reports (`counterex html`), SARIF 2.1.0, stdio MCP server (`counterex mcp`), 24 self-tests, and benchmarks.
