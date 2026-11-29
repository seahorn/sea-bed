-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lake
open Lake DSL

package seaBedManual

-- Verso v4.35.0 is the release for Lean 4.35.0, the toolchain of sea-bed.
-- It is fetched into this package's own .lake; lake-manifest.json pins
-- its revision and the revisions of its dependencies.
require verso from git "https://github.com/leanprover/verso.git" @ "v4.35.0"
require «sea-bed» from "../.."

@[default_target]
lean_lib Manual

lean_exe manual where
  root := `Main
  supportInterpreter := true
