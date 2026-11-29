#!/bin/bash
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# Time the manual elaborator of the passive form on sea programs.
#
# Usage: SEA_BIN=<dir with sea-opt> bench/passive/scale.sh <out-dir> <prog.mlir>...
#
# For each program: sea-opt (generic form, tracking applied), sea-bed-gen
# --passive, then the file elaborated by sea-bed-elab (the manual elaborator
# compiled in) and by `lean` (the same elaborator in Lean's interpreter),
# each with `sea_passive.stats` (items, keys, build / key check / addDecl
# times) and `Elab.async false` (addDecl includes the kernel). Prints wall
# time and peak RSS of each process (GNU time). Run `lake build sea-bed-gen
# sea-bed-elab` first.
set -euo pipefail
: "${SEA_BIN:?set SEA_BIN to the directory with sea-opt}"
out=$1; shift
mkdir -p "$out"
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
for f in "$@"; do
  name=$(basename "$f" .mlir | tr -c 'A-Za-z0-9_\n' '_')
  "$SEA_BIN/sea-opt" --sea-apply-tracking --mlir-print-op-generic "$f" -o "$out/$name.mlir"
  .lake/build/bin/sea-bed-gen --passive "$out/$name.mlir" "$out/$name.lean" "$name"
  { sed -n 1,2p "$out/$name.lean"
    echo 'set_option sea_passive.stats true'
    echo 'set_option Elab.async false'
    sed -n '3,$p' "$out/$name.lean"; } > "$out/${name}_stats.lean"
  echo "$name: $(grep -c '^sea_' "$out/$name.lean") lines"
  /usr/bin/time -f "  sea-bed-elab: %e s, %M KB" lake env .lake/build/bin/sea-bed-elab "$out/${name}_stats.lean"
  if [ "${SKIP_LEAN:-0}" != 1 ]; then
    /usr/bin/time -f "  lean: %e s, %M KB" lake env lean "$out/${name}_stats.lean"
  fi
done
