<p align="center">
  <img src="docs/assets/banner.svg" alt="sea-bed: the sea dialect in Lean" width="640">
</p>

<p align="center">
  <b>A formal, readable semantics of sea-mlir's <code>sea</code> dialect, in Lean.</b><br>
  Shallow and deep embeddings · passive form · certifying compiler · conformance with sea-run
</p>

<p align="center">
  <a href="https://seahorn.github.io/sea-bed/"><img src="https://img.shields.io/badge/docs-seahorn.github.io%2Fsea--bed-blue" alt="Documentation"></a>
  <a href="https://github.com/seahorn/sea-bed/actions/workflows/ci.yml"><img src="https://github.com/seahorn/sea-bed/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0%20WITH%20LLVM--exception-green" alt="License: Apache-2.0 WITH LLVM-exception"></a>
  <a href="https://github.com/seahorn/sea-mlir"><img src="https://img.shields.io/badge/semantics%20of-sea--mlir-lightgrey" alt="sea-mlir"></a>
</p>

---

sea-bed explains what a program in sea-mlir's `sea` dialect means, in
Lean. [sea-mlir](https://github.com/seahorn/sea-mlir) defines the dialect
through its interpreter, `sea-run`, written in C++ for speed and for its
role in fuzzing and counterexample replay. sea-bed says the same thing in
a form you can read and prove things about: most ops are a few lines of
Lean, and undefined behavior and the ways a run can end (a failed
assert, a memory error, a blocked path) are written out.

sea-run remains the reference. sea-bed is checked against it by running
both on a corpus of benchmark programs and comparing the outcomes.

## What it is for

- **Reading the semantics.** The manual chapter
  [The sea dialect in Lean](https://seahorn.github.io/sea-bed/#sea-dialect)
  goes op by op, for readers who know sea-mlir.
- **Proving sea programs correct.** A sea program becomes ordinary Lean
  `do` code, and Lean's `vcgen` tactic turns its asserts into goals.
- **Trusting a translation.** For a loop-free program, sea-bed produces
  the Lean program together with a kernel-checked proof that it means
  the same as the original.

## A taste

A sea program that stores two values and loads the first one back:

```mlir
%p  = sea.malloc %n align 8 [1] : i64 -> !sea.ptr<64>
%m1 = sea.store %m0[%p], %x inplace : !sea.mem<!sea.ptr<64>, i8>, i64
%m2 = sea.store %m1[%q], %y inplace : !sea.mem<!sea.ptr<64>, i8>, i32
%z  = sea.load %m2[%p] : !sea.mem<!sea.ptr<64>, i8> -> i64
%e  = sea.icmp eq, %z, %x : i64
sea.assert %e
```

The same program in sea-bed, and the theorem that no run fails:

```lean
def storeLoad : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let x ← Sea.nondet 64 2
  let y ← Sea.nondet 32 3
  let m1 ← Sea.store 8 m0 p x
  let m2 ← Sea.store 4 m1 (p.add 8) y
  let z ← Sea.load 8 m2 p
  Sea.check 0 (z == x)

theorem storeLoad_safe : Sea.Safe storeLoad := by
  vcgen [storeLoad]
  ...
```

The full example, with its proof, is
[SeaBed/Examples/StoreLoad.lean](SeaBed/Examples/StoreLoad.lean).

## Where to read next

- [The manual](https://seahorn.github.io/sea-bed/): the big picture, the
  two embeddings, the passive form, certificates, what each part trusts,
  and what it costs. Its source is in [docs/verso](docs/verso).
- [docs/Details.md](docs/Details.md): every module, tool and script, with
  commands.
- [docs/Release.md](docs/Release.md): what is in the current release.
- [CONTRIBUTING.md](CONTRIBUTING.md): how changes are made and reviewed.

## Build

Lean 4.35, no other dependencies:

```sh
lake build
```

Status: experimental, a research prototype.

## Authors

sea-bed was developed with an AI coding agent: **Claude** (Claude Code, by
Anthropic) wrote most of the code, proofs, tests and documentation, under
the direction of [Arie Gurfinkel](https://ece.uwaterloo.ca/~agurfink/)
(University of Waterloo), who designed sea-bed and leads the project. See
[AUTHORS](AUTHORS).

This work is supported by Anthropic through the Claude Team plan for
scientists, which provides access to Claude. Anthropic does not endorse
this project. Claude is a trademark of Anthropic.

## License

Apache License v2.0 with LLVM Exceptions; see [LICENSE](LICENSE) and
[AUTHORS](AUTHORS).
