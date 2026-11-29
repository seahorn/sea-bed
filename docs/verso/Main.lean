-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual

open Verso Doc Genre Manual

def main := manualMain (%doc Manual) (config := {
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no
})
