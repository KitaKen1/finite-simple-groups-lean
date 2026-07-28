#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Unitary/U42
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Unitary/U42
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in U42 Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the U42 proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Basic
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Words
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Graph
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Transitivity
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Transvections
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Cardinality
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.AutBound
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Sign
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Simplicity
build_module FiniteSimpleGroups.Sporadic.Unitary.U42.Statement

printf 'auditing axioms\n'
lake env lean scripts/U42AxiomAudit.lean

printf 'U42 generated modules verified\n'
