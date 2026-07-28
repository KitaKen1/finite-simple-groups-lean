#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" FiniteSimpleGroups/Sporadic/G24
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/G24
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in G24 Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the G24 proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.G24.Permutations
build_module FiniteSimpleGroups.Sporadic.G24.GraphRows
build_module FiniteSimpleGroups.Sporadic.G24.GraphNodupA
build_module FiniteSimpleGroups.Sporadic.G24.GraphNodupB
build_module FiniteSimpleGroups.Sporadic.G24.GraphData

shopt -s nullglob
graph_shards=(FiniteSimpleGroups/Sporadic/G24/GraphShards/Shard*.lean)
if ((${#graph_shards[@]} == 0)); then
  printf 'no G24 graph shards found\n' >&2
  exit 1
fi
for shard_file in "${graph_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.G24.Graph
build_module FiniteSimpleGroups.Sporadic.G24.Words
build_module FiniteSimpleGroups.Sporadic.G24.ChainWords
build_module FiniteSimpleGroups.Sporadic.G24.Residual
build_module FiniteSimpleGroups.Sporadic.G24.GeneratedSubgroup
build_module FiniteSimpleGroups.Sporadic.G24.Pins
build_module FiniteSimpleGroups.Sporadic.G24.Bridge

build_module FiniteSimpleGroups.Sporadic.G24.FamData
build_module FiniteSimpleGroups.Sporadic.G24.FamOrder
build_module FiniteSimpleGroups.Sporadic.G24.GhatData
build_module FiniteSimpleGroups.Sporadic.G24.FamTabsA
build_module FiniteSimpleGroups.Sporadic.G24.FamTabsB
build_module FiniteSimpleGroups.Sporadic.G24.FamTabsC
build_module FiniteSimpleGroups.Sporadic.G24.FamTabsD
build_module FiniteSimpleGroups.Sporadic.G24.FamTabsE
build_module FiniteSimpleGroups.Sporadic.G24.FamPerms

build_module FiniteSimpleGroups.Sporadic.G24.FamMapsCore
build_module FiniteSimpleGroups.Sporadic.G24.FamMapsA
build_module FiniteSimpleGroups.Sporadic.G24.FamMapsB
build_module FiniteSimpleGroups.Sporadic.G24.FamMapsC
build_module FiniteSimpleGroups.Sporadic.G24.FamMapsD
build_module FiniteSimpleGroups.Sporadic.G24.FamMapsE

build_module FiniteSimpleGroups.Sporadic.G24.DWord
build_module FiniteSimpleGroups.Sporadic.G24.FamLinked

build_module FiniteSimpleGroups.Sporadic.G24.HJGraph
build_module FiniteSimpleGroups.Sporadic.G24.HJPins
build_module FiniteSimpleGroups.Sporadic.G24.HJTailPerms
for k in 0 1 2 3 4 5 6 7; do
  build_module "FiniteSimpleGroups.Sporadic.G24.HJTail${k}"
done
build_module FiniteSimpleGroups.Sporadic.G24.HJDead
build_module FiniteSimpleGroups.Sporadic.G24.HJAssembly

ghat_shards=(FiniteSimpleGroups/Sporadic/G24/GhatPres/Shard*.lean)
if ((${#ghat_shards[@]} == 0)); then
  printf 'no G24 GhatPres shards found\n' >&2
  exit 1
fi
for shard_file in "${ghat_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.G24.OmegaData
build_module FiniteSimpleGroups.Sporadic.G24.ChainWords315

build_module FiniteSimpleGroups.Sporadic.G24.AutHJ
build_module FiniteSimpleGroups.Sporadic.G24.StabDescent
build_module FiniteSimpleGroups.Sporadic.G24.Cardinality
build_module FiniteSimpleGroups.Sporadic.G24.Simplicity
build_module FiniteSimpleGroups.Sporadic.G24.Statement
build_module FiniteSimpleGroups.Sporadic.G24.AutG416

printf 'G24 generated modules verified\n'
