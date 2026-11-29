#!/bin/bash
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# Time the certificate of sea programs (one block ending in halt) and of
# add chains: the shallow term and the kernel-checked proof that it is the
# program's outcome (SeaBed/Deep/CertElab.lean).
#
# Usage: SEA_BIN=<dir with sea-opt> bench/passive/cert.sh <out-dir> <prog.mlir | chain:N>...
#
# For each program: sea-opt (generic form, tracking applied), then a file
# with one `sea_cert_file` command elaborated by sea-bed-elab (the builder
# compiled in) with `sea_cert.stats` and `Elab.async false` (the times of
# addDecl are the kernel's). `chain:N` is `sea_cert_chain` with N adds.
# Prints wall time and peak RSS of each process (GNU time). ASYNC=1 leaves
# `Elab.async` on (the kernel checks run in tasks, but one after another:
# each waits for the previous declaration's check; the per-declaration
# times are then not the kernel's). CHUNK=<n> sets
# `sea_cert.chunk`. MULTI=1 uses `sea_cert_multi_file` (any loop-free
# program, several blocks and any terminators; CertMultiElab.lean) instead
# of `sea_cert_file`. Each certificate must use the standard axioms only
# (propext, Classical.choice, Quot.sound); the script fails on the first
# program that does not certify or uses another axiom. Run
# `lake build sea-bed-elab` first.
set -euo pipefail
out=$1; shift
mkdir -p "$out"
out=$(cd "$out" && pwd)
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
if [ "${MULTI:-0}" = 1 ]; then
  module=SeaBed.Deep.CertMultiElab cert=sea_cert_multi_file
else
  module=SeaBed.Deep.CertElab cert=sea_cert_file
fi
for f in "$@"; do
  case "$f" in
    chain:*)
      name=chain_${f#chain:}
      cmd="sea_cert_chain C ${f#chain:}" ;;
    *)
      : "${SEA_BIN:?set SEA_BIN to the directory with sea-opt}"
      name=$(basename "$f" .mlir | tr -c 'A-Za-z0-9_\n' '_')
      "$SEA_BIN/sea-opt" --sea-apply-tracking --mlir-print-op-generic "$f" -o "$out/$name.mlir"
      case "$out/$name.mlir" in *\"*|*\\*) echo "cert.sh: a path with a quote or backslash: $out/$name.mlir" >&2; exit 1 ;; esac
      cmd="$cert C \"$out/$name.mlir\"" ;;
  esac
  { echo "import $module"
    echo 'set_option sea_cert.stats true'
    if [ "${ASYNC:-0}" != 1 ]; then echo 'set_option Elab.async false'; fi
    if [ -n "${CHUNK:-}" ]; then echo "set_option sea_cert.chunk $CHUNK"; fi
    echo "$cmd"
    echo '#print axioms C.cert'; } > "$out/${name}_cert.lean"
  echo "$name:"
  /usr/bin/time -f "  sea-bed-elab: %e s, %M KB" lake env .lake/build/bin/sea-bed-elab \
    "$out/${name}_cert.lean" | tee "$out/${name}_cert.out"
  # Lean wraps a long axiom list over several lines: join them first. An
  # axiom list that is present but does not parse fails, as does a missing
  # line or an axiom outside the standard three.
  res="$out/${name}_cert.out"
  if grep -q "^'C\.cert' depends on axioms: " "$res"; then
    axioms=$(tr '\n' ' ' < "$res" \
      | sed -n "s/.*'C\.cert' depends on axioms: \[\([^]]*\)\].*/\1/p" | tr -d ' ')
    extra=$(printf '%s\n' "$axioms" | tr ',' '\n' \
      | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
    ok=$([ -n "$axioms" ] && [ -z "$extra" ] && echo 1 || echo 0)
  elif grep -q "^'C\.cert' does not depend on any axioms" "$res"; then
    ok=1
  else
    ok=0
  fi
  if [ "$ok" != 1 ]; then
    echo "cert.sh: $name: no certificate with the standard axioms only" >&2
    exit 1
  fi
done
