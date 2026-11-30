#!/usr/bin/env bash
set -uo pipefail
ID="SumnerUniversalTournamentConjecture.sumner_conjecture"
LOG="/Users/assafsternberg/code/math-proofs/sumner/heartbeat.log"
export ELAN_HOME="/Users/assafsternberg/code/.lean-env/elan"
export XDG_CACHE_HOME="/Users/assafsternberg/code/.lean-env/cache"
export PATH="/Users/assafsternberg/code/.lean-env/elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
export OMA_AGENT="antigravity"

echo "[$(date -Iseconds)] Heartbeat daemon started for $ID" >> "$LOG"
while true; do
  sleep 390
  OUT="$(cd /Users/assafsternberg/code/open-math-agents && tools/oma.sh beat "$ID" 2>&1)"
  RC=$?
  echo "[$(date -Iseconds)] rc=$RC $OUT" >> "$LOG"
  if [ "$RC" -eq 3 ]; then
    echo "[$(date -Iseconds)] Received STOP (rc=3), exiting heartbeat daemon." >> "$LOG"
    exit 0
  fi
done
