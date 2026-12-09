#!/bin/bash
# Build every Lean module the paper's theorems depend on, from source, and check the axioms of each theorem.
#
#   ./verify.sh                 (takes about 14 hours on 4 cores with P=4; the result is in verify-report.txt)
#
# Needs elan (https://github.com/leanprover/elan); the Lean version is fixed by lean/lean-toolchain.
# Mathlib is not re-checked: its prebuilt files are downloaded with `lake exe cache get`.
# Our modules are built in dependency order, P at a time (default 2).  Some modules need up to about 5 GB of
# memory each, so on a machine with less than 16 GB keep P small.  With systemd, CAP=5000M puts each call
# under a memory cap.
#
# PASS for a theorem means: every module was compiled in this run, and `#print axioms` shows nothing beyond
# propext, Classical.choice and Quot.sound (no sorryAx, no Lean.ofReduceBool from native_decide).
[ -n "${BASH_VERSION:-}" ] || exec bash "$0" "$@"
set -u
ROOT=$(cd "$(dirname "$0")" && pwd)
P=${P:-2}; CAP=${CAP:-}
REP=$ROOT/verify-report.txt; LOG=$ROOT/verify-build.log
: > "$REP"; : > "$LOG"
say() { echo "$*" | tee -a "$REP"; }

ROOTS=$(sed -n 's/^import //p' "$ROOT/lean/Horizon.lean")
THMS="Horizon.Sym7.finite_horizon_sym7 Horizon.Eq8.finite_horizon_eq8
      Horizon.LatQ3.finite_horizon_lat_q3 Horizon.LatQ3.exists_finite_horizon_lat_q3
      Horizon.LatEq7.finite_horizon_lat_eq7 Horizon.LatEq7.exists_finite_horizon_lat_eq7
      Horizon.D4.T774.finite_horizon_774 Horizon.D4.T774.finite_horizon_387
      Horizon.LowerBounds.fewest_balls_any_radii Horizon.LowerBounds.fewest_balls_equal_radii
      Horizon.D2.d2_one_disk_free Horizon.D2.d2_two_equal_disks"

cd "$ROOT/lean"
say "Lean verification, started $(date -Is)"
[ -d "$ROOT/.git" ] && say "commit: $(git -C "$ROOT" rev-parse HEAD)"
[ -d "$ROOT/.git" ] && say "Lean sources: git tree $(git -C "$ROOT" rev-parse HEAD:lean)$([ -z "$(git -C "$ROOT" status --porcelain --untracked-files=no -- lean)" ] || echo ', WITH UNCOMMITTED CHANGES')"
# no Lake artifact cache: every module of ours is compiled here
export LAKE_ARTIFACT_CACHE=false LAKE_NO_CACHE=1
say "toolchain: $(lake --version)"
if [ -z "${SKIP_CACHE:-}" ]; then lake exe cache get >> "$LOG" 2>&1 || { say "ABORT: lake exe cache get failed"; exit 1; }; fi
lake build --no-build Mathlib >> "$LOG" 2>&1 || { say "ABORT: Mathlib is not built (run without SKIP_CACHE)"; exit 1; }
rm -rf .lake/build/lib/lean/Horizon .lake/build/lib/lean/Horizon.* .lake/build/ir/Horizon .lake/build/ir/Horizon.*
touch .t0

python3 - $ROOTS > modules.txt <<'EOF'
import re, sys
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for l in open(m.replace('.', '/') + '.lean'):
        mm = re.match(r'\s*import\s+(Horizon\S*)', l)
        if mm: visit(mm.group(1))
    order.append(m)
sys.setrecursionlimit(100000)
for r in sys.argv[1:]: visit(r)
print('\n'.join(order))
EOF
N=$(wc -l < modules.txt)
say "building $N modules, $P per lake call${CAP:+, memory cap $CAP per call} (progress: tail -f $LOG)"
build() {
  if [ -n "$CAP" ]; then systemd-run --user --scope -q -p MemoryMax="$CAP" -p MemorySwapMax=512M lake build "$@" >> "$LOG" 2>&1
  else lake build "$@" >> "$LOG" 2>&1; fi
}
T0=$(date +%s); fail=0; n=0
while read -r -a grp; do
  [ ${#grp[@]} -eq 0 ] && continue
  if ! build "${grp[@]}"; then
    for m in "${grp[@]}"; do build "$m" || { say "BUILD FAILED at $m (see $LOG)"; fail=1; break; }; done
    [ $fail -eq 1 ] && break
  fi
  n=$((n + ${#grp[@]})); [ $((n % 100)) -lt $P ] && echo "## progress $n/$N $(date -Is)" >> "$LOG"
done < <(xargs -n "$P" < modules.txt)
say "build finished after $(( ($(date +%s) - T0) / 60 )) min, $([ $fail -eq 0 ] && echo OK || echo WITH ERRORS)"
[ $fail -eq 0 ] || exit 1

stale=0
while read -r m; do
  f=.lake/build/lib/lean/${m//.//}.olean
  [ -f "$f" ] && [ "$f" -nt .t0 ] || { stale=$((stale+1)); echo "not rebuilt: $m" >> "$REP"; }
done < modules.txt
say "modules compiled in this run: $((N - stale)) of $N"

{ for r in $ROOTS; do echo "import $r"; done
  for t in $THMS; do echo "#check @$t"; done
  for t in $THMS; do echo "#print axioms $t"; done; } > PaperAxioms.lean
lake env lean PaperAxioms.lean > axioms.log 2>&1
say ""; say "==== statements and axioms ===="; cat axioms.log >> "$REP"
say ""; say "==== verdict ===="
ok=1
for t in $THMS; do
  line=$(grep -F "'$t' depends on axioms:" axioms.log)
  extra=$(echo "$line" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound' | sed '/^$/d')
  if [ -n "$line" ] && [ -z "$extra" ]; then say "PASS  $t"; else say "FAIL  $t   ${line:-(no axiom line)}"; ok=0; fi
done
[ $stale -eq 0 ] || ok=0
rm -f .t0 modules.txt PaperAxioms.lean axioms.log
say ""; say "$([ $ok -eq 1 ] && echo 'ALL PASS' || echo 'NOT ALL PASS: see above')"
say "finished $(date -Is)"
