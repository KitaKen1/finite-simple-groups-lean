#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/He
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/He
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in He Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the He proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.He.Basic
build_module FiniteSimpleGroups.Sporadic.He.ChainGens
build_module FiniteSimpleGroups.Sporadic.He.ChainData
build_module FiniteSimpleGroups.Sporadic.He.SiftBase

# The sift-certificate bins are mutually independent (each imports only
# SiftBase), so check them HE_SIFT_JOBS at a time, one lake invocation
# per bin (~3 GB per lean process); concurrent invocations only read the
# already-built upstream traces.  A failed bin does not stop the others,
# but xargs then exits nonzero and `set -e` aborts before ChainSift.
nbins=$(ls FiniteSimpleGroups/Sporadic/He/SiftCert*.lean | wc -l | tr -d ' ')
if ((nbins == 0)); then
  printf 'no He sift-certificate bins found\n' >&2
  exit 1
fi
printf 'checking SiftCert0..%d (%s-way parallel)\n' "$((nbins - 1))" \
  "${HE_SIFT_JOBS:-4}"
seq 0 "$((nbins - 1))" | xargs -P "${HE_SIFT_JOBS:-4}" -I{} \
  lake --quiet build "+FiniteSimpleGroups.Sporadic.He.SiftCert{}"
build_module FiniteSimpleGroups.Sporadic.He.ChainSift
build_module FiniteSimpleGroups.Sporadic.He.ChainCard
build_module FiniteSimpleGroups.Sporadic.He.Suborbits
build_module FiniteSimpleGroups.Sporadic.He.SimplicityLemmas

# The S0 = Sp4(4) layer (its sift layer is tiny: 8 bins)
build_module FiniteSimpleGroups.Sporadic.He.S0Basic
build_module FiniteSimpleGroups.Sporadic.He.S0ChainGens
build_module FiniteSimpleGroups.Sporadic.He.S0ChainData
build_module FiniteSimpleGroups.Sporadic.He.S0SiftBase
ns0bins=$(ls FiniteSimpleGroups/Sporadic/He/S0SiftCert*.lean | wc -l | tr -d ' ')
printf 'checking S0SiftCert0..%d (%s-way parallel)\n' "$((ns0bins - 1))" \
  "${HE_SIFT_JOBS:-4}"
seq 0 "$((ns0bins - 1))" | xargs -P "${HE_SIFT_JOBS:-4}" -I{} \
  lake --quiet build "+FiniteSimpleGroups.Sporadic.He.S0SiftCert{}"
build_module FiniteSimpleGroups.Sporadic.He.S0ChainSift
build_module FiniteSimpleGroups.Sporadic.He.S0ChainCard
build_module FiniteSimpleGroups.Sporadic.He.S0Suborbits
build_module FiniteSimpleGroups.Sporadic.He.S0Simplicity

# He simplicity and public statements
build_module FiniteSimpleGroups.Sporadic.He.Simplicity
build_module FiniteSimpleGroups.Sporadic.He.Statement

printf 'auditing axioms\n'
lake env lean scripts/HeAxiomAudit.lean

printf 'He generated modules verified\n'
