# Contributing

sea-bed is developed in a private repository, `seahorn/sea-bed-dev`, and
published to the public repository, `seahorn/sea-bed`, through pull
requests. Changes from outside are welcome as pull requests against the
public repository; they go through the same checks and review.

## Build and check

```sh
lake build                                        # library, examples, tests
lake build sea-bed-gen sea-bed-run sea-bed-elab   # the tools
python3 docs/verso/build.py && python3 docs/verso/check.py   # the manual
just lint                                         # pre-commit checks
```

`just build` and `just docs` run the first and the third step. `just lint`
needs [pre-commit](https://pre-commit.com) (or prek); `pre-commit install`
runs the checks on the staged files of each commit. The checks are those
of the CI jobs (`.github/workflows/ci.yml`): lint, commits, build and docs.
New Lean, Python and shell files carry the two-line SPDX header
(`python3 utils/spdx.py --fix` adds it).

A change to the semantics, the certificates or the tools also states, in
its pull request, what it checked beyond CI: the conformance runs of
`bench/conform` or the certificate corpus (`docs/Release.md`), as it
applies.

## Proofs about runs

A unary fact about a loop, a property of the one end of a run, is proved
with the loop rule `Sea.Holds.loopFrom` (`SeaBed/Shallow/Loop.lean`) or a
principle built on it, not with an induction of its own on the fuel. A
new theorem that does its own induction on the fuel, on a body or on
blocks says in its docstring why the loop rule, or a later packaged
principle, does not apply: for instance that it relates two runs, or that
it is about a construct the rule does not cover, such as a box or the
deep interpreter. The chapter on the program logic of the manual lists
what the logic does not cover yet.

## Commits

Commit messages follow [Conventional Commits](https://www.conventionalcommits.org/):
`type(scope): subject`, header at most 72 characters, types `build`,
`chore`, `ci`, `docs`, `feat`, `fix`, `perf`, `refactor`, `revert`,
`style`, `test` (`.commitlintrc.yml`). The `commits` job checks every
commit of a pull request.

## Publishing from the development repository

The public history must not contain private material: local paths, notes,
internal labels, unpublished revisions. Publish a branch only after its
**whole history** is checked; removing a private reference in a later
commit does not remove it from the commits a push exposes.

### The initial publication

The guard files (`utils/publish.py`, the pre-push hook, the workflows)
assume that `seahorn/sea-bed` is the public repository. Once they are in
the development repository, nothing may be pushed to the private
repository under that name. The first publication is therefore done
once, in this order:

1. Rename the private repository to `seahorn/sea-bed-dev` and point the
   development clones' `origin` at the new name.
2. Create the public repository `seahorn/sea-bed`, empty.
3. Publish `main`, set up as in steps 2 and 3 below:
   `just publish main --strict --dry-run`, then `just publish main
   --strict`. The destination has no `main` yet, so `utils/publish.py`
   checks the whole history of the branch, not only new commits.
4. Add the `PRIVACY_TERMS` secret, enable Pages (source: GitHub Actions)
   with the deployment rules `main` and `v*` on the `github-pages`
   environment, and, after the first CI run has reported its checks,
   import the ruleset `.github/rulesets/main.json`.

On this first push the `commits` job is red: the earlier history does
not follow Conventional Commits. This is expected and does not affect
pull requests, where the job checks only the pull request's commits.

### Each publication

1. Start the branch from public `main` and bring onto it the commits
   meant for release.
2. Configure a remote named `public` for `seahorn/sea-bed`, install
   [gitleaks](https://github.com/gitleaks/gitleaks) (CI uses 8.30.0) and
   keep the private regexes of the privacy check outside the repository,
   or in an untracked `.privacy-terms` (one regex per line; it is ignored
   by Git).
3. Check, then publish:

   ```sh
   export SEA_PRIVACY_TERMS=<regex-file>
   just install-hooks                    # once: the pre-push guard
   just publish <branch> --strict --dry-run
   just publish <branch> --strict
   ```

   `utils/publish.py` fetches public `main`, checks every commit of the
   branch that is not on it (the changed files, the file names and the
   commit messages, with `utils/privacy-check.py`, and with gitleaks),
   pushes the exact commit it checked, and prints the `gh pr create`
   command. A finding refuses the push; the output names the commit, file,
   line and pattern, never the matching text. `python3 utils/publish.py
   --agent` describes the options.
4. Open the pull request. The required checks are the CI jobs lint,
   commits, build and docs; the `privacy` workflow scans the pull
   request's commits again with the `PRIVACY_TERMS` secret. One approving
   review is required, and pull requests are merged with merge commits.
5. After the merge, bring public `main` back into the development
   repository.

The pre-push hook applies the same check to any push to the public
repository. It accepts a new tag only on a commit already in public
`main`, checks the tag's name and message, and refuses to move a tag; a
release tag is made by a maintainer (`docs/Release.md`). Hooks are local
guards against accidents, not enforcement.

## License

By contributing you agree that your contribution is licensed under the
Apache License v2.0 with LLVM Exceptions (`LICENSE`).

<!-- SPDX-FileCopyrightText: 2026 The sea-bed Authors -->
<!-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception -->
