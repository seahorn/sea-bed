# sea-bed 0.9.0

sea-bed 0.9.0 follows sea-mlir
[v0.9.0](https://github.com/seahorn/sea-mlir/releases/tag/v0.9.0). From
this release on, a sea-bed release takes the number of the sea-mlir
release it follows and has been checked against. It is still a research
prototype; names, statements and the tools' output may change between
0.x releases.

## What changed since 0.1.0

- **`sea.loop`.** The shallow embedding has loops (`SeaBed/Shallow/Loop.lean`):
  an oracle keyed by loop context, a loop cut by a fuel (running out of
  fuel blocks the run), summaries with their refinement lemmas, and
  `loopSafe_of_inductive`. The deep embedding reads, checks, denotes and
  generates `sea.loop`, its summary regions (`inv`, `post j`) and inputs
  keyed by context, as `sea-run` reads them.
- **Keyed and shadow memories.** Memories of `w`-bit cells indexed by a
  pointer, by `!sea.key` or by a pair of keys (`SeaBed/Shallow/KMem.lean`),
  and `sea.shadow.key`. Shadow roles are inferred as sea-mlir's
  MemoryRoles infers them (`SeaBed/Deep/Roles.lean`).
- **`sea.mem.fill`** on byte and keyed memories (`SeaBed/Shallow/MemFill.lean`),
  with dense data read as MLIR reads it (a list, a splat, hex). A fill of
  more than 2^20 cells stops with `limit`, as in `sea-run`.
- **`sea.box.all`** and **`sea.box.set`** (stage 2): claims over an index
  box and a memory set over a box (`SeaBed/Shallow/Box.lean`,
  `SeaBed/Shallow/BoxSet.lean`).
- **Print ops** are no-ops (their output is not compared).
- **Memory updates without `inplace`** are accepted, with value
  semantics: `inplace` only lets sea-mlir reuse the storage. `sea-run`
  executes memory in place only and refuses them; `bench/conform/run.py`
  counts such runs as cut.
- **Manual.** The Lean code in the manual is colored like sea-mlir's code
  blocks.

Not yet covered: `sea.free`, CFG loops (cycles of blocks), word layouts,
placement, structs, and safety proofs of the large generated programs.
The passive form and the certificates cover loop-free programs without
keyed memories, fills or boxes, and refuse the others with a message;
docs/Details.md lists what each part refuses.

## Which sea-mlir it follows

- The reference semantics is that of `sea-run` in abstract mode at
  sea-mlir v0.9.0 (commit `23fcb30b`, checked at `f5bd86bf`, which has
  the same code; its sea-mlir code is that of v0.8.0, commit `067e18ac`,
  built with LLVM `3ef8b8cd3ba3`),
  with the deliberate differences listed in docs/Details.md: a load reads
  the memory version it is given, and a memory update without `inplace`
  runs.
- Documentation comments cite sea-mlir's sources by file and line. The
  parts added for this release cite `067e18ac`; older parts cite the
  commits they were written against (`e15adaa`, `7883f99`, `fa8f224`).
- The conformance corpus is the five families of
  [seahorn/sea-mlir-bench](https://github.com/seahorn/sea-mlir-bench) at
  commit `1916e53`: vcc (234 programs), stellar (119), firedancer (128),
  crafted (20) and nki (356), 857 in all. Against `sea-run` v0.9.0, 852
  agree, values included, and 0 disagree; the other 5 use `seaimp` ops,
  which sea-bed does not read. The generated engine agrees on the same
  852 against `sea-run` at `067e18ac`, the same sea-mlir code.
  The passive form agrees with the evaluator on every compared run.
- Certificates: the 843 programs of the 0.1.0 corpus certify with the
  standard axioms only; the 9 programs with `sea.mem.fill` and the 5 with
  `seaimp` ops are refused with a message.

The building, checks, release and versioning sections below hold for
this release.

# sea-bed 0.1.0

The first public release of sea-bed: Lean semantics for the `sea` MLIR
dialect of [sea-mlir](https://github.com/seahorn/sea-mlir). It is a
research prototype. Names, statements and the output of the tools may
change between 0.x releases. The manual is at
<https://seahorn.github.io/sea-bed/>.

## What is in it

- **The shallow embedding** (`SeaBed/Shallow`): a sea program is readable
  `do` code in the monad `Sea` (nondeterminism through an oracle,
  `assume`, `assert`, abstract memory). It runs, so it can be compared
  with sea-mlir's interpreter `sea-run`, and Lean's `vcgen` tactic
  generates its verification conditions. Memory is abstract: pointers are
  (object, offset) pairs, byte memories are values, and memory-safety
  violations are outcomes. Programs with branches are one function per
  block, with a contract per join block, so the verification conditions
  grow linearly in the number of blocks.
- **The deep embedding** (`SeaBed/Deep`): a parser of MLIR's generic
  form, a checker that resolves a program into a core AST, and the
  denotation `Prog.denote` of a core program in the shallow embedding.
  `Prog.run`, a compiled evaluator, is proved equal to it.
- **The passive form** (`SeaBed/Deep/Passive*.lean`): every op as a total
  let, then the checks of each block. `passivize_sound` proves that it
  has the program's outcome. It is printed as typed Lean and elaborated
  by a manual elaborator that is checked against Lean's.
- **Certificates** (`SeaBed/Deep/Cert*.lean`): the commands
  `sea_cert_prog`, `sea_cert_file`, `sea_cert_multi_prog` and
  `sea_cert_multi_file` give, for a loop-free program, a shallow term and
  a kernel-checked theorem that it is the program's outcome, using the
  standard axioms only, in time close to linear in the program.
- **The tools** (`lake build sea-bed-gen sea-bed-run sea-bed-elab`):
  - `sea-bed-gen`: writes a sea program as a shallow Lean file (with
    `--trace`, the value trace of `sea-run --trace`; with `--passive`, the
    passive form);
  - `sea-bed-run`: runs a program's denotation, compiled, on the
    all-zero oracle and on given inputs;
  - `sea-bed-elab`: Lean's frontend with the passive and certificate
    elaborators compiled in.
- **Examples and tests** (`SeaBed/Examples`, `SeaBed/Tests`), built by
  `lake build`.
- **Benchmarks and conformance** (`bench/`): `bench/conform/run.py`
  compares generated programs with `sea-run` by outcome or by value
  traces; `bench/arith` holds 21 programs on wide multiplication and
  division with a baseline; `bench/passive` times the passive elaborator
  and the certificates.
- **The manual** (`docs/verso`): a Verso manual of the design, built by
  `docs/verso/build.py` and published at
  <https://seahorn.github.io/sea-bed/>.

Not yet covered: `sea.free`, CFG loops (cycles of blocks; `sea.loop` is
covered), word layouts, placement, structs, and safety proofs of the
large generated programs. The certificates
cover loop-free programs; docs/Details.md lists what they refuse.

## Which sea-mlir it follows

The reference semantics is that of `sea-run` in abstract mode, with
one deliberate difference: a load reads the memory version it is given,
as sea-mlir's verification conditions do, where `sea-run` reads the
current contents (they agree unless a program reads an earlier version
after a clobber).

- The semantics follows sea-mlir commit `e15adaa`, which is part of
  sea-mlir v0.6.0. The documentation comments cite its sources by file
  and line at that commit (`SeaBed/Shallow/Monad.lean` lists the
  abbreviations).
- The value traces follow the `sea-run --trace` format of sea-mlir
  commit `7883f99`, part of sea-mlir v0.6.1 (`SeaBed/Deep/Trace.lean`).
- The conformance corpus is the five families of
  [seahorn/sea-mlir-bench](https://github.com/seahorn/sea-mlir-bench)
  at commit `7a15feb`: vcc (228 programs), stellar (119), firedancer
  (120), crafted (20) and nki (356), 843 in all.

Later sea-mlir releases may change the dialect or `sea-run`; sea-bed
0.1.0 is not tested against them.

## Building

| Dependency | Version | Notes |
|---|---|---|
| Lean | 4.35.0 (`lean-toolchain`) | installed by [elan](https://github.com/leanprover/elan) on the first `lake` call |
| Lake packages | none | the library needs only Lean's own `Std` |
| Python 3 | 3.11 or later | the manual's scripts, `bench/`, `utils/` |
| Verso | `v4.35.0` | the manual only; pinned by `docs/verso/lake-manifest.json` and fetched on its first build |
| sea-mlir (`sea-opt`, `sea-run`, `sea-vc`) | see above | `bench/` only, to turn programs into the generic form and to compare |

```sh
lake build                                        # library, examples, tests
lake build sea-bed-gen sea-bed-run sea-bed-elab   # the tools
python3 docs/verso/build.py && python3 docs/verso/check.py   # the manual
```

`just build`, `just docs` and `just lint` run the same steps and the lint
checks. Linux (x86-64) is the platform built and tested.

## Checks

Every pull request and every push to main runs the CI jobs of
`.github/workflows/ci.yml`; they are the required checks:

| job | what it checks |
|---|---|
| lint | whitespace, final newlines, YAML / TOML / JSON, Python (ruff), shell (shellcheck), the workflows (actionlint), SPDX headers and REUSE, the privacy check; the fixture tests of the privacy check and the publish script |
| commits | Conventional Commits, header at most 72 characters |
| build | `lake build` (the tests in `SeaBed/Tests` are part of it), the tools, a smoke run of each tool, the unit tests of `bench/conform/reach.py` |
| docs | the manual builds without unexpected warnings, and `docs/verso/check.py` passes on the rendered site |

### The pre-release gate: the corpus certifies

The certificates are tested in CI on small programs only. Before a
release, every program of the conformance corpus that the certificates
cover must certify with `sea_cert_multi_file`, using the standard axioms
only. This gate needs a
sea-mlir build (`sea-opt`) and a checkout of sea-mlir-bench, so it runs
locally and not in CI:

```sh
lake build sea-bed-elab
ls <sea-mlir-bench>/{vcc,stellar,firedancer,crafted,nki}/*.mlir \
  | xargs -P 4 -n 1 env MULTI=1 SEA_BIN=<sea-mlir>/bin \
      bench/passive/cert.sh <out-dir> > <out-dir>.log
```

`bench/passive/cert.sh` turns each program into the generic form with
`sea-opt`, runs its certificate in `sea-bed-elab`, and fails on a program
that does not certify or whose theorem uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`; `xargs` then exits
non-zero. The gate passes when every program certifies, except those
refused with a message for an op the certificates do not cover (for
0.9.0: the 9 programs with `sea.mem.fill` and the 5 with `seaimp` ops;
`xargs` then exits 123, and the log names each refusal).

Cost, as measured on the corpus with 4 parallel jobs (`-P 4`): all 843
programs certify, each with only `propext`, `Classical.choice` and
`Quot.sound`, in about 14 minutes of wall time. The kernel time summed
over the programs is about 1,500 s, and their wall times sum to about
3,200 s. The largest program (an nki gather program of about 270,000
ops) takes about 86 s of wall time and 3 GB of memory; each job needs up
to about 3 GB, so `-P 4` needs about 12 GB.

## Making a release

1. Run the certificate gate above on the commit to release; every
   program must certify or be refused with a message.
2. Update the release notes at the top of this file: the version, what
   is in it, and what changed.
3. After the release notes are merged, a maintainer tags the merged
   commit of public `main` as `vX.Y.Z`, by hand, and pushes the tag
   (`git push public vX.Y.Z`). `just publish` never pushes tags; the
   pre-push hook accepts a new tag only on a commit already in public
   `main`, so a tag publishes no unreviewed content.
4. The new tag runs `.github/workflows/docs.yml`, which deploys the
   manual.

## Versioning

Releases are tagged `v<major>.<minor>.<patch>`; the manual is deployed
from main and from each tag.

During 0.x:
- The minor version changes when what a theorem states changes (the
  semantics, the form of a certificate), when the sea-mlir revision that
  the semantics follows moves, when the Lean toolchain moves, or when
  the tools' command line or output change incompatibly.
- The patch version changes for fixes, new proofs and tests, performance,
  and documentation. Statements are unchanged.

## Reporting a bug

Open an issue on [seahorn/sea-bed](https://github.com/seahorn/sea-bed)
with the sea-bed version or commit, the exact command, and the smallest
program that shows the problem. A disagreement with `sea-run` should
name the sea-mlir version and give the `sea-run` command. A certificate
that the kernel accepts for a wrong outcome, or a theorem that uses a
non-standard axiom, is always a bug.
