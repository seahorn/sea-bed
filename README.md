# sea-bed

Lean semantics for the `sea` MLIR dialect of
[sea-mlir](https://github.com/seahorn/sea-mlir).

- **Shallow embedding** (`SeaBed/Shallow`): each sea program is readable
  `do` code over a small effect class (nondeterminism, `assume`, `assert`).
  It runs, so it can be compared with the reference interpreter `sea-run`,
  and Lean's `vcgen` tactic generates its verification conditions.
- **Deep embedding** (`SeaBed/Deep`): an AST of imported sea programs and a
  denotation into the shallow embedding.

The reference semantics is that of `sea-run`. Programs are abstract:
pointers are (object, offset) pairs, and memory-safety violations are
outcomes, not assumptions.

Status: experimental.

## Build

```sh
lake build
```

Lean 4.35, no dependencies.
