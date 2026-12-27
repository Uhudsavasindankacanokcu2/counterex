# counterex formal verification and concurrency gate

Before shipping concurrent state machines, locking code, or fixed-width integer bounds checks:

1. **Prove integer bounds guards mathematically:** run `counterex overflow --width 64 --assume "..." --assert "..."` (or MCP tool `counterex_overflow`) to prove `UNSAT` or obtain a concrete wraparound counterexample.
2. **Model-check concurrent protocols:** write a concise `.cx` spec and run `counterex check <spec.cx>` (or `counterex_check`) to exhaustively verify invariants, deadlock freedom, and Tarjan SCC liveness across all actor interleavings.
3. **Scan source code for lock cycles and wrap guards:** run `counterex scan . --fail-on high` (or `counterex_scan`) to catch cross-function AB-BA lock cycles, synchronous mutex holds across `.await`, and wrapping bounds guards with CDCL witnesses.
