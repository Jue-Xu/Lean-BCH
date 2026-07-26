#!/bin/bash
# Memory-safe build of the BCH library on a RAM-constrained machine.
#
# Why this exists: a plain `lake build` builds modules in parallel, and
# Lake 5.0 has NO `-j`/`--jobs` flag to throttle it. After Basic is done,
# Lake elaborates SmallSDischarge (8k lines) and SepticTaylor (23k lines)
# at the SAME time, so peak RSS is the SUM of two huge modules. On an
# 18 GB machine that swaps hard.
#
# This script instead builds the BCH modules ONE AT A TIME, in dependency
# order, with a separate `lake build` invocation per module. Each
# invocation finds every dependency already built, so exactly one `lean`
# process runs at a time: peak RSS = the single biggest module, never a
# sum. (Up-to-date modules just replay from cache — fast, no compile.)
#
#   * LEAN_NUM_THREADS=4 caps each `lean` process's thread pool, so fewer
#     declarations within one module elaborate in parallel (lower peak).
#   * runs scripts/mem_watchdog.sh as a backstop.
#   * tees timestamped progress to /tmp/lean_build.log, with per-module
#     elapsed times — cross-reference against the watchdog's RSS log.
#
# Usage:
#   scripts/build_safe.sh                       # build the whole BCH library
#   scripts/build_safe.sh BCH.SymmetricQuintic  # specific module(s)
#   LEAN_NUM_THREADS=6 scripts/build_safe.sh     # raise the cap if RAM is free
set -u
cd "$(dirname "$0")/.." || exit 1

export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
BUILDLOG=/tmp/lean_build.log

# BCH modules in dependency (topological) order — one valid linearization
# of the import graph. Building in this order means every `lake build`
# below sees its dependencies already compiled.
DEFAULT_MODS=(
  BCH.LogSeries
  BCH.ChildsBasis
  BCH.Basic
  BCH.SexticMixed
  BCH.QuinticMixed
  BCH.SmallSDischarge
  BCH.RemainderBounds
  BCH.SepticTaylor
  BCH.SymmetricQuinticCore
  BCH.SymmetricSepticPhaseBC
  BCH.SymmetricSepticPieces
  BCH.SymmetricSepticAssembly
  BCH.SymmetricQuintic
  BCH.Palindromic
  BCH.SuzukiSepticMatch
  BCH.SuzukiSepticMatchWords
  BCH.Suzuki5Quintic
)

if [ "$#" -gt 0 ]; then
  MODS=("$@")
else
  MODS=("${DEFAULT_MODS[@]}")
fi

log() { printf '%s %s\n' "$(date +%H:%M:%S)" "$*" | tee -a "$BUILDLOG"; }

: > "$BUILDLOG"
log "build_safe start — sequential build, LEAN_NUM_THREADS=${LEAN_NUM_THREADS}"
log "modules: ${MODS[*]}"

# Backstop watchdog (kills only a runaway *Lean* — see mem_watchdog.sh).
scripts/mem_watchdog.sh &
WD=$!
trap 'kill "$WD" 2>/dev/null' EXIT

overall=0
for mod in "${MODS[@]}"; do
  log ">>> building $mod"
  mstart=$(date +%s)
  lake build "$mod" 2>&1 \
    | while IFS= read -r line; do printf '%s   %s\n' "$(date +%H:%M:%S)" "$line"; done \
    | tee -a "$BUILDLOG"
  status=${PIPESTATUS[0]}
  elapsed=$(( $(date +%s) - mstart ))
  if [ "$status" -ne 0 ]; then
    log "<<< FAILED $mod (exit $status) after ${elapsed}s — stopping"
    overall=$status
    break
  fi
  log "<<< done $mod (${elapsed}s)"
done

if [ "$overall" -eq 0 ]; then
  log "build_safe: SUCCESS — all modules built"
else
  log "build_safe: FAILED — see $BUILDLOG and /tmp/k7_watchdog.log"
fi
exit "$overall"
