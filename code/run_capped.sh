#!/bin/bash
# Run a long job so that running out of memory kills only the job, never the tmux/Claude session.
#
# On 2026-09-30 04:04 a certify4d job inside the tmux scope hit a global OOM (7.1G RAM + 15.9G swap); the
# kernel killed the python, and systemd's default OOMPolicy=stop then stopped the WHOLE tmux scope.
# Here the job gets its own transient scope with
#   MemoryMax        hard cap -> a memcg-local OOM (never global),
#   MemorySwapMax    small swap allowance -> dies fast instead of thrashing the box,
#   OOMPolicy=continue, and oom_score_adj=1000 (choom) -> if a global OOM happens anyway, the job is picked first.
# The exit code is appended to the log; 137 = killed (OOM). Keep the sum of caps under ~5.5G (7.7G box).
#
# usage: CAP=1400M [SWAP=512M] run_capped.sh <log> <command...>
set -u
log=$1; shift
CAP=${CAP:-1400M}; SWAP=${SWAP:-512M}
systemd-run --user --scope -q -p MemoryMax="$CAP" -p MemorySwapMax="$SWAP" -p OOMPolicy=continue \
    choom -n 1000 -- nice "$@" >> "$log" 2>&1
rc=$?
if [ $rc -eq 137 ]; then msg="KILLED (rc 137: OOM at cap $CAP, or kill -9)"; else msg="rc $rc"; fi
echo "## run_capped: exit $msg at $(date -Is)" >> "$log"
exit $rc
