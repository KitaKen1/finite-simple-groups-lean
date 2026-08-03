#!/usr/bin/env bash
# Fetch the He build artifacts from the EC2 verification host and replay
# the axiom audit locally (Co2-style: the cert layer runs remotely, the
# audit is replayed against the returned oleans).
#
# Usage: bash scripts/fetch_he_artifacts.sh <host-ip> <pem-path>
set -euo pipefail

HOST="${1:?usage: fetch_he_artifacts.sh <host-ip> <pem-path>}"
PEM="${2:?usage: fetch_he_artifacts.sh <host-ip> <pem-path>}"

cd "$(dirname "$0")/.."

echo "=== packing artifacts on $HOST"
ssh -i "$PEM" "ubuntu@$HOST" '
  cd ~/fsg/.lake/build
  tar czf ~/he_artifacts.tar.gz \
    lib/lean/FiniteSimpleGroups/Sporadic/He \
    lib/lean/FiniteSimpleGroups/Sporadic/He.olean \
    lib/lean/FiniteSimpleGroups/Sporadic/He.ilean \
    lib/lean/FiniteSimpleGroups/Sporadic/He.trace 2>/dev/null ||
  tar czf ~/he_artifacts.tar.gz \
    lib/lean/FiniteSimpleGroups/Sporadic/He
  ls -la ~/he_artifacts.tar.gz'

echo "=== fetching"
scp -i "$PEM" "ubuntu@$HOST:~/he_artifacts.tar.gz" /tmp/he_artifacts.tar.gz

echo "=== unpacking into .lake/build"
tar xzf /tmp/he_artifacts.tar.gz -C .lake/build/

echo "=== fetching the remote verification log"
scp -i "$PEM" "ubuntu@$HOST:~/check_he.log" /tmp/check_he_ec2.log
grep -E "verified|CHECK_HE_EXIT|error" /tmp/check_he_ec2.log | tail -5

echo "=== replaying the axiom audit locally"
lake env lean scripts/HeAxiomAudit.lean

echo "=== done"
