#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Unitary/U52
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Unitary/U52
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in U52 Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the U52 proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Basic
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Words
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Graph
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Transitivity
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Transvections
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Cardinality
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.AutBound
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Sign
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Simplicity
build_module FiniteSimpleGroups.Sporadic.Unitary.U52.Statement

printf 'auditing axioms\n'
lake env lean scripts/U52AxiomAudit.lean

printf 'U52 generated modules verified\n'
