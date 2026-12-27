---
name: counterex
description: Exhaustive finite-state concurrent model checker, Tarjan SCC livelock detector, and cross-function AB-BA mutex lock-cycle scanner. Use when verifying state machines, auth/payment race conditions, distributed locks, or mutex hierarchies.
---

# counterex

Model-check concurrent protocols and scan source repositories for deadlocks and wraparound guards completely offline.

## Quick Commands

- Run a `.cx`, TLA+ (`.tla`), or Alloy (`.als`) model specification (with optional actor-pool symmetry reduction):
  ```sh
  counterex check double-spend-toctou
  counterex check spec.tla --symmetry
  counterex import spec.als -o spec.cx
  counterex templates --verify-all
  ```
- Scan a repository for AB-BA lock cycles, async mutex holds, and wrapping bounds guards:
  ```sh
  counterex scan . --fail-on high
  counterex scan . --format sarif
  ```
- Generate a zero-CDN HTML Actor Swimlane trace report:
  ```sh
  counterex html double-spend-toctou -o trace.html
  ```

## MCP Tools

When running `counterex mcp`, call `counterex_check`, `counterex_import`, `counterex_overflow`, `counterex_scan`, or `counterex_templates`.
