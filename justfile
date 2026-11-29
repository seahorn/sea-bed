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
