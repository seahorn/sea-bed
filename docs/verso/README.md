# The sea-bed manual

A [Verso](https://github.com/leanprover/verso) manual for sea-bed: the
high-level picture, the two embeddings and the program logic of runs, the
sea dialect read from the side of sea-mlir, the passive form, certificates,
symbolic verification conditions, what is trusted, and measured costs. It explains the ideas and shows the
statements; it does not walk through the proofs.

The published manual is at <https://seahorn.github.io/sea-bed/>, deployed
from `main` and from release tags by `.github/workflows/docs.yml`; the
`docs` job of `.github/workflows/ci.yml` builds and checks it on every
pull request.

The manual is a Lake package of its own. It requires sea-bed by the
relative path `../..`, so `lake build` at the repository root neither
builds nor fetches anything for it.

## Build

From the repository root:

```sh
python3 docs/verso/build.py
python3 docs/verso/check.py
```

`build.py` checks the pins, runs `lake build manual` and
`lake exe manual --output _out` in this directory, and writes a
line-numbered page for each source file next to the site, so that the
manual's source links work offline. The site is
`docs/verso/_out/html-single/index.html`.

The first build fetches Verso and its dependencies into
`docs/verso/.lake/packages` (network access needed once) and compiles
them: about three minutes of wall time with `LEAN_NUM_THREADS=8`, about
13 CPU-minutes. Later builds take well under a minute.

`check.py` checks the rendered site: every local link has a target, the
key declarations are rendered from the library, a document with a
wrong expected output fails to elaborate, and every `--verso-*` property
that `theme.css` sets occurs in Verso's own CSS.

`theme.css` gives the manual the colors and fonts of the sea-mlir
documentation. It sets only Verso's `--verso-*` custom properties, plus
one rule for the color of links, and loads Inter and JetBrains Mono from
Google Fonts as sea-mlir's site does. `Main.lean` copies it into the site
and links it last in `<head>`.

The same steps by hand:

```sh
cd docs/verso
lake build manual
lake exe manual --output _out
```

## Versions

Lean 4.35.0, as sea-bed (`lean-toolchain` here must equal the one at the
root). Verso is required by git at the tag `v4.35.0`, revision
`304b8561790c50222551c937ce02928df0d5b445`; `lake-manifest.json` pins it
and its dependencies. Do not run `lake update` here unless you mean to
move them. To move to another Lean release, change the toolchain, the tag
in `lakefile.lean` and `VERSO_REV` in `build.py` together.

## Read

Serve the site over HTTP; some hover data is fetched on demand, so opening
`index.html` as a local file is not enough.

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs/verso/_out/html-single
```

Then open `http://localhost:8000`.

## What is checked by Lean

- A box with a signature and a documentation comment is rendered by Verso
  from the compiled library (`{docstring Name}`). The text is the
  library's own; a renamed or removed declaration fails the build.
- A `lean` code block is elaborated when the chapter is built: the
  definitions, the `example`s that state how a definition unfolds, the
  proofs, and the commands `sea_passive`, `sea_cert_prog` and
  `sea_cert_multi_prog`.
- A `leanOutput` block is compared with what Lean printed for the named
  block; a difference fails the build.
- Plain code blocks (sea MLIR, the pipeline picture, shell commands) and
  all numbers are written by hand. The numbers are those of the root
  `README.md`.

## Warnings

The build prints one warning for each constructor or structure field that
has no documentation comment in the library and is rendered in a box
(`'SeaBed.Outcome.blocked' is not documented.`). Verso cannot silence
them. `build.py` allows exactly this kind of warning and fails on any
other.

## Maintain

- `Manual.lean` is the title page and the order of the chapters;
  `Manual/*.lean` are the chapters, written by hand.
- The running example (`Demo.roundTrip`, `Demo.text`, `Demo.core`, ...) is
  defined in the chapters' `lean` blocks; a later chapter imports the
  earlier ones.
- A chapter imports only the library modules it shows. None imports
  `SeaBed.Tests`.
- Source links have the form `source/<path from the root>.html`, with an
  optional `#L<line>`; `check.py` verifies them.
- `check.py` verifies that each `#L<line>` anchor exists, not that it still
  points at the intended declaration; recheck line links after editing a
  linked source file.
