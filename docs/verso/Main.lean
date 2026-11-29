-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual

open Verso Doc Genre Manual

-- The logo (docs/assets/logo.svg) is copied next to index.html, shown in
-- the header and used as the favicon. The header links to "./", the
-- site's own root: the default "/" would leave the /sea-bed/ subpath of
-- GitHub Pages. The path is relative to this directory, where build.py
-- runs `lake exe manual`.
def main := manualMain (%doc Manual) (config := {
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no
  extraFilesHtml := [("../assets/logo.svg", "logo.svg")]
  logo := some "logo.svg"
  logoLink := some "./"
  extraHead := #[.tag "link" #[("rel", "icon"), ("type", "image/svg+xml"), ("href", "logo.svg")] .empty]
})
