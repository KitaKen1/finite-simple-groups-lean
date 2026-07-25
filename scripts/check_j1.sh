#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
if rg -n --glob '*.lean' "$forbidden_pattern" \
    FiniteSimpleGroups/Sporadic/J1.lean \
    FiniteSimpleGroups/Sporadic/J1; then
  printf 'forbidden proof escape hatch found in J1 Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the J1 proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

# Build independent certificate families first, one module invocation at a
# time, so they cannot overlap the graph kernel reductions.
build_module FiniteSimpleGroups.Sporadic.J1.L211.Simplicity
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.Families
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.Words
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.GraphData

shopt -s nullglob
shard_files=(
  FiniteSimpleGroups/Sporadic/J1/Certificates/GraphShards/Shard*.lean
)
if ((${#shard_files[@]} == 0)); then
  printf 'no J1 graph shards found\n' >&2
  exit 1
fi

for shard_file in "${shard_files[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

# Finish the dependency chain in an order that also makes interrupted checks
# resumable from the last completed .olean.
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.Graph
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.StabilizerChain
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.ChainOrbits
build_module FiniteSimpleGroups.Sporadic.J1.Certificates.FinalStabilizer
build_module FiniteSimpleGroups.Sporadic.J1.Cardinality
build_module FiniteSimpleGroups.Sporadic.J1.FamilyHom
build_module FiniteSimpleGroups.Sporadic.J1.PointStabilizer
build_module FiniteSimpleGroups.Sporadic.J1.Simplicity
build_module FiniteSimpleGroups.Sporadic.J1.Statement
build_module FiniteSimpleGroups.Sporadic.J1

printf 'auditing public J1 and L2(11) theorem dependencies\n'
lake env lean scripts/J1AxiomAudit.lean
