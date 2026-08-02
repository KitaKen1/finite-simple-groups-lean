#!/usr/bin/env bash
# Memory-guarded wrapper for check_fi22.sh: kills any lean process of THIS
# project's toolchain (v4.30.0) whose RSS exceeds the cap, so a runaway
# kernel reduction can never push the host into swap.  The driver then
# fails at that module, which is the signal to shard it further.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"

CAP_KB=${FI22_RSS_CAP_KB:-6815744}   # 6.5 GiB default

nice -n 15 bash scripts/check_fi22.sh &
DRIVER=$!

while kill -0 "$DRIVER" 2>/dev/null; do
  for pid in $(pgrep -f "leanprover--lean4---v4.30.0/bin/lean" 2>/dev/null); do
    rss=$(ps -o rss= -p "$pid" 2>/dev/null | tr -d ' ')
    if [ -n "${rss:-}" ] && [ "$rss" -gt "$CAP_KB" ]; then
      echo "WATCHDOG: killing lean pid $pid (rss ${rss} KB > cap ${CAP_KB} KB)" >&2
      kill -9 "$pid" 2>/dev/null
    fi
  done
  sleep 10
done
wait "$DRIVER"
