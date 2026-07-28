#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" FiniteSimpleGroups/Sporadic/Suz
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \
      FiniteSimpleGroups/Sporadic/Suz
  fi
}
if scan_sources; then
  printf 'forbidden proof escape hatch found in Suz Lean source\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the Suz proof-escape scan\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {
  printf 'checking %s\n' "$1"
  lake --quiet build "+$1"
}

build_module FiniteSimpleGroups.Sporadic.Suz.SuzMask

shopt -s nullglob
symm_shards=(FiniteSimpleGroups/Sporadic/Suz/Symm/*.lean)
for shard_file in "${symm_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done
build_module FiniteSimpleGroups.Sporadic.Suz.SymmA

for g in Suza Suzb Suzc Suzd Suze Suzf; do
  build_module "FiniteSimpleGroups.Sporadic.Suz.Perm${g}"
done
build_module FiniteSimpleGroups.Sporadic.Suz.MaskCore

shopt -s nullglob
transport_shards=(FiniteSimpleGroups/Sporadic/Suz/Transport/*.lean)
if ((${#transport_shards[@]} == 0)); then
  printf 'no Suz transport shards found\n' >&2
  exit 1
fi
for shard_file in "${transport_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done

build_module FiniteSimpleGroups.Sporadic.Suz.Preserves
build_module FiniteSimpleGroups.Sporadic.Suz.Words
build_module FiniteSimpleGroups.Sporadic.Suz.ChainLevel0
build_module FiniteSimpleGroups.Sporadic.Suz.ChainStab416
build_module FiniteSimpleGroups.Sporadic.Suz.ChainStabFam
build_module FiniteSimpleGroups.Sporadic.Suz.BetaData
build_module FiniteSimpleGroups.Sporadic.Suz.SuzGroup
build_module FiniteSimpleGroups.Sporadic.Suz.SuzDWord
build_module FiniteSimpleGroups.Sporadic.Suz.SuzSign
build_module FiniteSimpleGroups.Sporadic.Suz.SuzResidual
build_module FiniteSimpleGroups.Sporadic.G24.AutG416
build_module FiniteSimpleGroups.Sporadic.Suz.RhoData
for i in 0 1 2 3; do
  build_module "FiniteSimpleGroups.Sporadic.Suz.Bridge416Shards.Shard${i}"
done
build_module FiniteSimpleGroups.Sporadic.Suz.Bridge416

beta_shards=(FiniteSimpleGroups/Sporadic/Suz/BetaTransport/*.lean)
for shard_file in "${beta_shards[@]}"; do
  shard_module="${shard_file%.lean}"
  shard_module="${shard_module//\//.}"
  build_module "$shard_module"
done
build_module FiniteSimpleGroups.Sporadic.Suz.BetaPres
build_module FiniteSimpleGroups.Sporadic.Suz.SuzResidual
build_module FiniteSimpleGroups.Sporadic.G24.AutG416
build_module FiniteSimpleGroups.Sporadic.Suz.RhoData
for i in 0 1 2 3; do
  build_module "FiniteSimpleGroups.Sporadic.Suz.Bridge416Shards.Shard${i}"
done
build_module FiniteSimpleGroups.Sporadic.Suz.Bridge416
build_module FiniteSimpleGroups.Sporadic.Suz.SuzDescent
build_module FiniteSimpleGroups.Sporadic.Suz.SuzCardinality
build_module FiniteSimpleGroups.Sporadic.Suz.SuzSimplicity
build_module FiniteSimpleGroups.Sporadic.Suz.SuzMain
build_module FiniteSimpleGroups.Sporadic.Suz.Statement

printf 'Suz generated modules verified\n'
