#!/bin/bash
# Memory watchdog for heavy Lean builds (macOS).
#
# Polls system memory pressure + total `lean` RSS, and SIGKILLs the build
# (`lean` / `lake build`) if memory gets dangerous — so a runaway build
# fails cleanly instead of thrashing/crashing the machine.
#
# Usage:  scripts/mem_watchdog.sh &      (start alongside a `lake build`)
# Log:    /tmp/k7_watchdog.log
#
# Triggers a kill on:
#   * memory pressure level >= 2 (warn/critical) sustained >= 2 polls, or
#   * total lean RSS >= RSS_CAP_GB.

LOG=/tmp/k7_watchdog.log
RSS_CAP_GB=13            # hard cap on summed lean RSS
POLL=2                   # seconds between polls
MAX_RUNTIME=10800        # 3 h absolute cap on the watchdog itself

echo "watchdog start $(date)" > "$LOG"
start=$(date +%s)
warn=0
idle=0

while true; do
  now=$(date +%s)
  [ $((now - start)) -gt "$MAX_RUNTIME" ] && { echo "watchdog timeout $(date)" >> "$LOG"; exit 0; }

  running=0
  pgrep -x lean >/dev/null 2>&1 && running=1
  pgrep -f "lake build" >/dev/null 2>&1 && running=1
  if [ "$running" -eq 0 ]; then
    idle=$((idle + 1))
    # ~16 s with no build process -> assume the build finished; exit.
    [ "$idle" -ge 8 ] && { echo "no build process — watchdog exit $(date)" >> "$LOG"; exit 0; }
    sleep "$POLL"; continue
  fi
  idle=0

  pressure=$(sysctl -n kern.memorystatus_vm_pressure_level 2>/dev/null || echo 1)
  rss_kb=$(ps -A -o rss=,comm= 2>/dev/null | awk 'tolower($2) ~ /lean/ {s+=$1} END{print s+0}')
  rss_gb=$((rss_kb / 1048576))
  echo "$(date +%H:%M:%S) pressure=$pressure leanRSS=${rss_gb}GB" >> "$LOG"

  case "$pressure" in
    ''|*[!0-9]*) pressure=1 ;;
  esac
  if [ "$pressure" -ge 2 ]; then warn=$((warn + 1)); else warn=0; fi

  if [ "$warn" -ge 2 ] || [ "$rss_gb" -ge "$RSS_CAP_GB" ]; then
    echo "WATCHDOG KILL $(date): pressure=$pressure warn=$warn leanRSS=${rss_gb}GB" >> "$LOG"
    pkill -9 -x lean
    pkill -9 -f "lake build"
    echo "killed — build aborted to protect the machine" >> "$LOG"
    exit 1
  fi
  sleep "$POLL"
done
