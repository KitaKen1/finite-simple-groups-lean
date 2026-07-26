#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/McL.lean \
      FiniteSimpleGroups/Sporadic/McL
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/McL.lean \
      FiniteSimpleGroups/Sporadic/McL
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in McL Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the McL proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

# The U43 layer first: data, graph shards, word tables, transvection
# shards (one letter per module), then the layer-level proofs.
build_module FiniteSimpleGroups.Sporadic.McL.U43.Basic
build_module FiniteSimpleGroups.Sporadic.McL.U43.Words
build_module FiniteSimpleGroups.Sporadic.McL.U43.GQData

shopt -s nullglob
gq_shards=(FiniteSimpleGroups/Sporadic/McL/U43/GQShards/Shard*.lean)
if ((${#gq_shards[@]} == 0)); then
  printf 'no U43 GQ shards found\n' >&2
  exit 1
fi
for shard_file in "${gq_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.McL.U43.GQGraph
build_module FiniteSimpleGroups.Sporadic.McL.U43.Transitivity
build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvData
build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvDataI
build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvDataB
build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvTables
build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvCertsA
build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvCertsB

tr_shards=(FiniteSimpleGroups/Sporadic/McL/U43/TransvShards/Shard*.lean)
if ((${#tr_shards[@]} == 0)); then
  printf 'no U43 transvection shards found\n' >&2
  exit 1
fi
for shard_file in "${tr_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.McL.U43.TransvAssembly
build_module FiniteSimpleGroups.Sporadic.McL.U43.Cardinality
build_module FiniteSimpleGroups.Sporadic.McL.U43.Simplicity

# The McL layer: permutations, families, graph data and shards, chain
# words, edge-parity counts, the final-stabilizer propagation, and the
# assembled proofs.
build_module FiniteSimpleGroups.Sporadic.McL.Permutations
build_module FiniteSimpleGroups.Sporadic.McL.GeneratedSubgroup
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.Words
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.Families

fi_shards=(FiniteSimpleGroups/Sporadic/McL/Certificates/FamilyIdxShards/Shard*.lean)
if ((${#fi_shards[@]} == 0)); then
  printf 'no McL FamilyIdx shards found\n' >&2
  exit 1
fi
for shard_file in "${fi_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.McL.Certificates.FamilyIdx
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.GraphRows
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.GraphNodupA
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.GraphNodupB
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.GraphData

graph_shards=(FiniteSimpleGroups/Sporadic/McL/Certificates/GraphShards/Shard*.lean)
if ((${#graph_shards[@]} == 0)); then
  printf 'no McL graph shards found\n' >&2
  exit 1
fi
for shard_file in "${graph_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.McL.Certificates.Graph
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.StabilizerChain
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.ChainOrbits
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeParityData

edge_shards=(FiniteSimpleGroups/Sporadic/McL/Certificates/EdgeShards/Shard*.lean)
if ((${#edge_shards[@]} == 0)); then
  printf 'no McL edge shards found\n' >&2
  exit 1
fi
for shard_file in "${edge_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeCounts
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.SignPowFour
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeAction
build_module FiniteSimpleGroups.Sporadic.McL.Certificates.FinalStabilizer
build_module FiniteSimpleGroups.Sporadic.McL.FamilyHomDefs

fh_shards=(FiniteSimpleGroups/Sporadic/McL/FamilyHomShards/Shard*.lean)
if ((${#fh_shards[@]} == 0)); then
  printf 'no McL FamilyHom shards found\n' >&2
  exit 1
fi
for shard_file in "${fh_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.McL.FamilyHom
build_module FiniteSimpleGroups.Sporadic.McL.Cardinality
build_module FiniteSimpleGroups.Sporadic.McL.PointStabilizer
build_module FiniteSimpleGroups.Sporadic.McL.Simplicity
build_module FiniteSimpleGroups.Sporadic.McL.Statement
build_module FiniteSimpleGroups.Sporadic.McL

printf 'auditing public McL and U4(3) theorem dependencies\n'
lake env lean scripts/McLAxiomAudit.lean
