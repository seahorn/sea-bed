# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# List the recipes.
default:
    @just --list

# Check all unpublished commits, then push the checked branch (CONTRIBUTING.md).
publish branch *args:
    python3 utils/publish.py {{quote(branch)}} {{args}}

# Install the public-remote pre-push guard; refuses to overwrite a different hook.
install-hooks:
    python3 utils/publish.py --install-hook

# Run the checks of .pre-commit-config.yaml (whitespace, Python, shell, workflows, SPDX, REUSE, privacy) with prek or pre-commit; default: every file
lint *args="--all-files":
    if command -v prek >/dev/null; then prek run {{args}}; else pre-commit run {{args}}; fi

# Build the library with its examples and tests, and the executables (the build job of CI)
build:
    lake build
    lake build sea-bed-gen sea-bed-run sea-bed-elab

# Build the Verso manual and check the rendered site (docs/verso/README.md)
docs:
    python3 docs/verso/build.py
    python3 docs/verso/check.py
