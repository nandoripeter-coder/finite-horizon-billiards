#!/bin/bash
# Write the Lean data of the 981-ball table on T^4 (lean/Horizon/D4/T981/ and lean/Horizon/D4/Skel8/) from
#   results/d4-local-lmD-2.npz       the table (centres over 96, radii over 10000)
#   results/d4-skel-D4star6.npz      the 8-ball skeleton
#   results/d4-lean-census.json      the census of skeleton directions
# The hand-written modules (D4/*.lean, D4/T981/Final.lean) are not touched.  Takes about an hour.
# usage: code/d4_emit_all.sh          (python3 with numpy and sympy)
set -eu
cd "$(dirname "$0")"
PY=${PY:-python3}
DIRS=$($PY -c "
import itertools
reps=[(0,0,0,1),(0,0,1,1),(0,1,1,1),(1,1,1,1),(1,1,1,3)]
out=set()
for rep in reps:
    for perm in itertools.permutations(rep):
        for sg in itertools.product((1,-1),repeat=4):
            v=tuple(a*b for a,b in zip(perm,sg)); f=next(x for x in v if x)
            out.add(v if f>0 else tuple(-x for x in v))
ds=sorted(out,key=lambda p:(sum(x*x for x in p),p)); assert len(ds)==72
print(';'.join(','.join(map(str,p)) for p in ds))")
TAB=../results/d4-local-lmD-2.npz
echo "== skeleton $(date -Is)";        $PY -u d4_emit_skel.py
echo "== skeleton margins $(date -Is)"; $PY -u d4_emit_margins.py      # splits the plane certificates (memory)
rm -f ../lean/Horizon/D4/Skel8/Certs.lean                              # an index module no proof imports
echo "== 72 directions $(date -Is)";   $PY -u d4_emit_lean.py "$TAB" T981 "$DIRS"
echo "== disjointness $(date -Is)";    $PY -u d4_emit_disj.py T981 981 5000
echo "== statement $(date -Is)";       $PY -u d4_emit_table.py "$TAB" T981 72
echo "== done $(date -Is)"
