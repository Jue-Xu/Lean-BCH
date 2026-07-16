#!/bin/bash
# Memory watchdog for heavy Lean builds (macOS).
#
# Backstop for `lake build` on a RAM-constrained machine: SIGKILLs the
# build if — and ONLY if — *Lean itself* is the memory problem, so a
# runaway elaboration fails cleanly instead of thrashing the machine.
#
# It deliberately does NOT kill on system-wide memory pressure alone.
# `kern.memorystatus_vm_pressure_level` is global: it sits at 2 ("warn")
# permanently whenever unrelated apps (browsers, julia, ...) hold the
# RAM, so a build can be at pressure>=2 with near-zero Lean RSS. The
# previous version killed every build ~4 s in at leanRSS=0GB for exactly
# that reason. Every kill here is gated on Lean's own summed RSS.
#
# Usage:  scripts/mem_watchdog.sh &      (start alongside a `lake build`)
# Log:    /tmp/k7_watchdog.log
#
# Tunables (environment overrides):
#   RSS_CAP_GB     hard cap on summed `lean` RSS                  (default 13)
#   LEAN_FLOOR_GB  min Lean RSS before a low-memory kill applies  (default 6)
#   FREE_FLOOR_MB  "free memory critically low" threshold         (default 500)
#   SUSTAIN        consecutive bad polls before a low-memory kill (default 5)

LOG=/tmp/k7_watchdog.log
RSS_CAP_GB=${RSS_CAP_GB:-13}
LEAN_FLOOR_GB=${LEAN_FLOOR_GB:-6}
FREE_FLOOR_MB=${FREE_FLOOR_MB:-500}
SUSTAIN=${SUSTAIN:-5}
POLL=3                    # seconds between polls
MAX_RUNTIME=14400         # 4 h absolute cap on the watchdog itself

PAGESIZE=$(sysctl -n hw.pagesize 2>/dev/null || echo 16384)

# Reclaimable memory (MB): free + inactive + speculative + purgeable pages.
free_mb() {
  vm_stat 2>/dev/null | awk -v ps="$PAGESIZE" '
    /Pages free/        {gsub(/\./,"",$3); f=$3}
    /Pages inactive/    {gsub(/\./,"",$3); i=$3}
    /Pages speculative/ {gsub(/\./,"",$3); s=$3}
    /Pages purgeable/   {gsub(/\./,"",$3); p=$3}
    END {print int((f+i+s+p)*ps/1048576)}'
}

echo "watchdog start $(date) — RSS_CAP=${RSS_CAP_GB}G LEAN_FLOOR=${LEAN_FLOOR_GB}G FREE_FLOOR=${FREE_FLOOR_MB}M SUSTAIN=${SUSTAIN}" > "$LOG"
start=$(date +%s)
bad=0
idle=0

while true; do
  now=$(date +%s)
  [ $((now - start)) -gt "$MAX_RUNTIME" ] && { echo "watchdog timeout $(date)" >> "$LOG"; exit 0; }

  running=0
  pgrep -x lean >/dev/null 2>&1 && running=1
  pgrep -f "lake build" >/dev/null 2>&1 && running=1
  if [ "$running" -eq 0 ]; then
    idle=$((idle + 1))
    # ~18 s with no build process -> assume the build finished; exit.
    [ "$idle" -ge 6 ] && { echo "no build process — watchdog exit $(date)" >> "$LOG"; exit 0; }
    sleep "$POLL"; continue
  fi
  idle=0

  rss_kb=$(ps -A -o rss=,comm= 2>/dev/null | awk 'tolower($2) ~ /lean/ {s+=$1} END{print s+0}')
  rss_gb=$((rss_kb / 1048576))
  free=$(free_mb)
  echo "$(date +%H:%M:%S) leanRSS=${rss_gb}GB freeMem=${free}MB bad=${bad}" >> "$LOG"

  # (1) Hard cap on Lean's OWN memory — a genuine runaway. Kill at once.
  if [ "$rss_gb" -ge "$RSS_CAP_GB" ]; then
    echo "WATCHDOG KILL $(date): Lean RSS ${rss_gb}GB >= cap ${RSS_CAP_GB}GB" >> "$LOG"
    pkill -9 -x lean; pkill -9 -f "lake build"
    echo "killed — Lean RSS over hard cap" >> "$LOG"
    exit 1
  fi

  # (2) Machine starved AND Lean is itself a major consumer. If free
  #     memory is low but Lean RSS is small, the build is NOT the
  #     culprit — leave it alone (this was the old false-positive bug).
  if [ "$free" -lt "$FREE_FLOOR_MB" ] && [ "$rss_gb" -ge "$LEAN_FLOOR_GB" ]; then
    bad=$((bad + 1))
  else
    bad=0
  fi
  if [ "$bad" -ge "$SUSTAIN" ]; then
    echo "WATCHDOG KILL $(date): freeMem ${free}MB < ${FREE_FLOOR_MB}MB sustained ${bad} polls, leanRSS=${rss_gb}GB" >> "$LOG"
    pkill -9 -x lean; pkill -9 -f "lake build"
    echo "killed — machine starved with Lean as a major consumer" >> "$LOG"
    exit 1
  fi
  sleep "$POLL"
done
