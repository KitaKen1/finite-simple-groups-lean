#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" FiniteSimpleGroups/Sporadic/Co3
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Co3
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in Co3 Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the Co3 proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.Co3.Permutations
build_module FiniteSimpleGroups.Sporadic.Co3.DescData

shopt -s nullglob
desc_shards=(FiniteSimpleGroups/Sporadic/Co3/DescShards/Shard*.lean)
if ((${#desc_shards[@]} == 0)); then
  printf 'no Co3 descendant shards found\n' >&2
  exit 1
fi
for shard_file in "${desc_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.Co3.GraphPres
build_module FiniteSimpleGroups.Sporadic.Co3.GeneratedSubgroup
build_module FiniteSimpleGroups.Sporadic.Co3.Words

tail_chunks=(FiniteSimpleGroups/Sporadic/Co3/TailChunks/Chunk*.lean)
if ((${#tail_chunks[@]} == 0)); then
  printf 'no Co3 tail chunks found\n' >&2
  exit 1
fi
for chunk_file in "${tail_chunks[@]}"; do
  chunk_module="${chunk_file%.lean}"
  chunk_module="${chunk_module//\//.}"
  build_module "$chunk_module"
done

build_module FiniteSimpleGroups.Sporadic.Co3.TailCert
build_module FiniteSimpleGroups.Sporadic.Co3.Residual
build_module FiniteSimpleGroups.Sporadic.Co3.Restrict
build_module FiniteSimpleGroups.Sporadic.Co3.ChainOrbits
build_module FiniteSimpleGroups.Sporadic.Co3.Cardinality
build_module FiniteSimpleGroups.Sporadic.Co3.Simplicity
build_module FiniteSimpleGroups.Sporadic.Co3.Statement
build_module FiniteSimpleGroups.Sporadic.Co3

printf 'auditing public Co3 theorem dependencies\n'
lake env lean scripts/Co3AxiomAudit.lean
