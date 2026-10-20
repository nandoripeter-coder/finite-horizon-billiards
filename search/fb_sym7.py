"""Polish the 7-ball candidate (one ball ~1/2 at 0 + two P-orbits of 3) for margin, then build an
EXACTLY P-symmetric rational table (P:(x,y,z)->(z,x,y)) and verify it exactly."""
import sys, math, itertools
import numpy as np
from fractions import Fraction as F
import fb_slp
from fb_slp import Dir, primitive_dirs
from fb_verify import load, verify, save, check_disjoint

HALF = "--half" in sys.argv
P = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], float)
cfg, Cq, Rq = load("results/fewballs/m7-first.json")
C = np.array([[float(x) for x in c] for c in Cq]); R = np.array([float(r) for r in Rq])
k = int(np.argmax(R)); C = (C - C[k]) % 1
order = [k] + [i for i in range(7) if i != k]
C, R = C[order], R[order]
# group orbits
reps, groups, seen = [], [], {0}
for i in range(1, 7):
    if i in seen: continue
    g = [i]
    for _ in range(2):
        tgt = (P @ C[g[-1]]) % 1
        j = [t for t in range(7) if np.abs(((C[t] - tgt + .5) % 1) - .5).max() < 1e-3][0]
        g.append(j)
    seen.update(g); groups.append(g)
C = np.vstack([C[0]] + [C[g] for g in groups]); R = np.concatenate([[R[0]]] + [R[g] for g in groups])
fb_slp.PTIES = [(0, 0, P), (1, 2, P), (2, 3, P), (4, 5, P), (5, 6, P)]
dirs = [Dir(p) for p in primitive_dirs(8)]
tgt = float(sys.argv[1]) if len(sys.argv) > 1 else 6e-4
C2, R2, worst, ok = (fb_slp.slp(C, R, dirs, log=print, target=tgt, GAP=2e-4) if tgt > 0 else (C, R, None, True))
print("polished worst", worst, "radii", R2)
C2 = (C2 - C2[0]) % 1
for den in [1000, 2000, 5000, 10000, 20000, 50000, 100000]:
    rep1 = tuple(F(round(x * den), den) % 1 for x in C2[1]); rep2 = tuple(F(round(x * den), den) % 1 for x in C2[4])
    rot = lambda v: (v[2], v[0], v[1])
    Cs = [(F(0), F(0), F(0)), rep1, rot(rep1), rot(rot(rep1)), rep2, rot(rep2), rot(rot(rep2))]
    rd = 10 * den
    Rs = [F(math.floor(float(r) * rd), rd) for r in [R2[0], R2[1], R2[1], R2[1], R2[4], R2[4], R2[4]]]
    Rs[0] = F(1, 2) if HALF else min(Rs[0], F(1, 2) - F(1, rd))
    for _ in range(400):
        ok, info = check_disjoint(Cs, Rs)
        if ok: break
        i, j = info[0], info[1]
        for q in (i, j):
            grp = [0] if q == 0 else ([1, 2, 3] if q <= 3 else [4, 5, 6])
            for g in grp: Rs[g] -= F(1, rd)
    res = verify(Cs, Rs, verbose=False)
    print(den, "r =", [str(x) for x in (Rs[0], Rs[1], Rs[4])], "reps", [str(x) for x in rep1], [str(x) for x in rep2], res["pass"], res.get("fails"))
    if res["pass"]:
        save(f"results/fewballs/sym7-D{den}.json", Cs, Rs, name=f"symmetric 7: 1 ball + two P-orbits, D={den}", extra={"verify": res})
        break
