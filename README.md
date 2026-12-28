<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.svg" />
    <img alt="counterex" src="assets/logo-dark.svg" width="440" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/Uhudsavasindankacanokcu2/counterex/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/Uhudsavasindankacanokcu2/counterex/actions/workflows/ci.yml/badge.svg" /></a>
  <a href="https://github.com/Uhudsavasindankacanokcu2/counterex/releases"><img alt="Release" src="https://img.shields.io/github/v/release/Uhudsavasindankacanokcu2/counterex" /></a>
  <a href="LICENSE"><img alt="License: MIT" src="https://img.shields.io/badge/license-MIT-blue.svg" /></a>
  <a href="https://github.com/sponsors/Uhudsavasindankacanokcu2"><img alt="Sponsor" src="https://img.shields.io/badge/Sponsor-%E2%9D%A4-ea4aaa" /></a>
</p>

# counterex

**[Try Live WebAssembly Formal Verification Studio](https://uhudsavasindankacanokcu2.github.io/counterex/)** (runs 100% locally in your browser via `docs/counterex.wasm`, zero backend)

Single-binary, zero-dependency Rust formal verification engine for everyday systems engineering and AI coding agents:

- **Bit-Exact Modular Integer & Overflow Theorem Prover (`counterex overflow`):** Clean-room 2-watched-literal CDCL SAT solver (`src/sat.rs`) with 1-UIP conflict learning and bit-blasted arithmetic/comparison/shift circuits (`src/bv.rs`) over `u8`, `u16`, `u32`, `u64`, and signed `i8`..`i64`. Either proves `UNSAT` mathematically across all `2^(W*k)` inputs or emits a concrete crashing assignment in milliseconds.
- **Exhaustive Multi-Actor Model Checker (`counterex check`):** Explores all reachable actor interleavings via BFS (`src/model.rs`) to find the guaranteed shortest counterexample trace for invariant violations, domain overflows, deadlocks, and Tarjan SCC livelock/starvation cycles.
- **Static Concurrency & Wrapping-Guard Scanner (`counterex scan`):** Builds a cross-function mutex lock-order graph (`CX-LOCK-CYCLE`), catches synchronous mutex guards held across `.await` (`CX-AWAIT-LOCK`), detects filesystem TOCTOU races (`CX-TOCTOU-CHECK`), and invokes the embedded CDCL solver inline to attach concrete wraparound witnesses to `offset + len <= buf_len` bounds guards (`CX-WRAP-GUARD`).

<p align="center">
  <img alt="counterex terminal showcase" src="assets/terminal.svg" width="800" />
</p>

```mermaid
flowchart LR
  A["Formula (u8..u64 / i8..i64)"] --> B["Bit-Blaster (Tseitin CNF)"]
  B --> C["CDCL SAT Solver (2-WL + 1-UIP)"]
  C --> D["VERIFIED (UNSAT) or Concrete Witness"]
  E[".cx Concurrent Spec"] --> F["BFS State Explorer + Tarjan SCC"]
  F --> G["Shortest Trace + SVG Swimlane"]
  H["Rust / Go / C / TS / Py Source"] --> I["Lock-Order Graph + Guard Scanner"]
  I --> C
```

## Install

Claude Code Marketplace:

```sh
claude plugin install counterex --marketplace Uhudsavasindankacanokcu2/counterex
```

Homebrew:

```sh
brew install Uhudsavasindankacanokcu2/tap/counterex
```

From source (Rust 1.85+, zero crates downloaded):

```sh
cargo build --release
install -m 755 target/release/counterex ~/.local/bin/counterex
```

## Quick Examples

Prove or break a 64-bit buffer wraparound guard using exact CDCL bit-blasting:

```sh
counterex overflow --width 64 \
  --assume "block_num > 0 && block_num * 64512 < 1048576" \
  --assert "no_umul_overflow(block_num, 64512)"
```

Verify the safe subtraction-reordered 32-bit guard across all `2^64` `(offset, len)` pairs:

```sh
counterex overflow --width 32 \
  --assume "buf_len == 4096 && offset <= buf_len && len <= buf_len - offset" \
  --assert "no_uadd_overflow(offset, len) && offset + len <= buf_len"
```

Find the guaranteed shortest 4-step double-spend interleaving (or verify all 8 built-in buggy-vs-fixed concurrency specs):

```sh
counterex check double-spend-toctou
counterex templates --verify-all
counterex html double-spend-toctou -o trace.html
```

## Commands

```text
counterex check <SPEC.cx|FILE.tla|FILE.als|TEMPLATE|-> [--max-states 200000] [--symmetry] [--no-deadlock] [--json]
counterex import <FILE.tla|FILE.als|-> [-o OUT.cx]
counterex overflow --assert <EXPR> [--assume <EXPR>...] [--width 8|16|32|64] [--signed] [--json]
counterex scan <PATH...> [--fail-on low|medium|high|critical] [--format text|json|sarif] [--comment-body]
counterex templates [--show <ID>] [--fixed] [--verify-all]
counterex html <SPEC.cx|FILE.tla|FILE.als|TEMPLATE> [-o counterex-report.html] [--max-states 200000]
counterex mcp
counterex selftest
counterex bench
```

`counterex import` and `counterex check` natively accept TLA+/PlusCal (`.tla`) and Alloy (`.als`) finite-state subset specs. Pass `--symmetry` (or declare `symmetry pool { w1, w2, w3, w4 }` inside a `.cx` model) to canonicalize homogeneous actor pools and collapse `N!` symmetric permutations during BFS.

## Built-in Templates

`double-spend-toctou`, `oauth-refresh-race`, `fencing-token-lock`, `ab-ba-deadlock`, `two-phase-commit`, `u64-dma-wrap`, `sliding-window-burst`, and `webhook-idempotency`.

## AI Agent Integration (MCP + Plugins)

Start the stdio JSON-RPC 2.0 MCP server (`counterex mcp`) exposing `counterex_overflow`, `counterex_check`, `counterex_import`, `counterex_scan`, and `counterex_templates`:

```json
{
  "mcpServers": {
    "counterex": {
      "command": "counterex",
      "args": ["mcp"]
    }
  }
}
```

Native plugin manifests and skills are included for Antigravity (`plugin.json`), Claude Code (`.claude-plugin/plugin.json`), Codex (`.codex-plugin/plugin.json`), Cursor (`.cursor-plugin/plugin.json`), and Gemini CLI (`gemini-extension.json`).

## Performance

Measured on Apple M2 (`counterex bench`):

- **BFS State-Space Explorer:** 65,536 states / 245,760 transitions verified in **27.12 ms** (~2.42M states/sec)
- **64-bit CDCL Bitvector Prover:** 10 full `u64` SAT/UNSAT proofs (103,570 total CNF clauses) in **165.12 ms** (16.51 ms/proof)
- **Binary Size:** 570 KB stripped release binary, zero external crates

## License

MIT. See [LICENSE](LICENSE) and [SECURITY.md](SECURITY.md).
