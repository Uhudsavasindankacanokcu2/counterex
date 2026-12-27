---
name: counterex-overflow
description: Mathematically prove or find exact wraparound counterexamples for u8/u16/u32/u64 and i8/i16/i32/i64 integer bounds checks using counterex's clean-room bit-blasted CDCL SAT solver.
---

# counterex-overflow

Use `counterex overflow` (or MCP tool `counterex_overflow`) to verify pointer arithmetic, slice bounds guards, and multiplication checks without external SMT dependencies.

## Usage

```sh
counterex overflow --width 32 \
  --assume "buf_len == 4096 && len > 0 && offset + len <= buf_len" \
  --assert "offset <= buf_len && len <= buf_len - offset"
```

## Supported Predicates

- Operators: `+`, `-`, `*`, `&`, `|`, `^`, `~`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `!`, `=>`.
- Built-in overflow predicates: `uadd_overflow(a, b)`, `no_uadd_overflow(a, b)`, `usub_underflow(a, b)`, `umul_overflow(a, b)`, `no_umul_overflow(a, b)`.
- Use `--signed` for two's complement signed checks (`i8`, `i16`, `i32`, `i64`).
