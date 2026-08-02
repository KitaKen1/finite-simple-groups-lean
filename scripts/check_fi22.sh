#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Fi22
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Fi22
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in Fi22 Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the Fi22 proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.Fi22.Basic
build_module FiniteSimpleGroups.Sporadic.Fi22.ChainGens
build_module FiniteSimpleGroups.Sporadic.Fi22.ChainData
build_module FiniteSimpleGroups.Sporadic.Fi22.SiftBase

# The sift-certificate bins are mutually independent (each imports only
# SiftBase), so check them CO2_SIFT_JOBS at a time, one lake invocation per
# bin (~3 GB per lean process); this lake has no --jobs flag, and
# concurrent invocations only read the already-built upstream traces.  A
# failed bin does not stop the others, but xargs then exits nonzero and
# `set -e` aborts before ChainSift.  The bin count is read off the
# generated sources.
nbins=$(ls FiniteSimpleGroups/Sporadic/Fi22/SiftCert*.lean | wc -l | tr -d ' ')
if ((nbins == 0)); then
  printf 'no Fi22 sift-certificate bins found\n' >&2
  exit 1
fi
printf 'checking SiftCert0..%d (%s-way parallel)\n' "$((nbins - 1))" \
  "${CO2_SIFT_JOBS:-4}"
seq 0 "$((nbins - 1))" | xargs -P "${CO2_SIFT_JOBS:-4}" -I{} \
  lake --quiet build "+FiniteSimpleGroups.Sporadic.Fi22.SiftCert{}"
build_module FiniteSimpleGroups.Sporadic.Fi22.ChainSift
build_module FiniteSimpleGroups.Sporadic.Fi22.ChainCard
build_module FiniteSimpleGroups.Sporadic.Fi22.Suborbits
build_module FiniteSimpleGroups.Sporadic.Fi22.Simplicity
build_module FiniteSimpleGroups.Sporadic.Fi22.Statement

printf 'auditing axioms\n'
lake env lean scripts/Fi22AxiomAudit.lean

printf 'Fi22 generated modules verified\n'
