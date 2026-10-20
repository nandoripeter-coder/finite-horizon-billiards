"""Warm-started symmetric descendants of sym8 (P-invariant, P:(x,y,z)->(z,x,y)).
A/B: delete a core ball (-> 1 diagonal + 2 orbits = 7); C: replace one patch orbit by two
diagonal balls (-> 4 diagonal + 1 orbit = 7).  SLP with PTIES, jittered restarts, exact verify."""
import sys, time
import numpy as np
import fb_slp
from fb_slp import Dir, primitive_dirs, attempt, pair_gaps
from fb_verify import load

P = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], float)
cfg, Cq, Rq = load("results/fewballs/sym8.json")
C0 = np.array([[float(x) for x in c] for c in Cq]); R0 = np.array([float(r) for r in Rq])
def orbit_of(i):
    out = [i]
    for _ in range(2):
        tgt = (P @ C0[out[-1]]) % 1
        j = [k for k in range(8) if np.abs(((C0[k] - tgt + .5) % 1) - .5).max() < 1e-9]
        out.append(j[0])
    return out
orb1 = orbit_of(2); orb2 = [k for k in range(2, 8) if k not in orb1]
orb2 = orbit_of(orb2[0])
print("orbits", orb1, orb2, flush=True)
variant = sys.argv[1]; seed = int(sys.argv[2]); rng = np.random.default_rng(seed)
dirs = [Dir(p) for p in primitive_dirs(6)]
t0 = time.time()
for st in range(int(sys.argv[3])):
    if variant in "AB":
        keep_diag = [1] if variant == "A" else [0]
        diag = [C0[k] for k in keep_diag]; dr = [R0[k] for k in keep_diag]
        orbs = [orb1, orb2]
    else:
        diag = [C0[0], C0[1], np.array([.25, .25, .25]), np.array([.75, .75, .75])]
        dr = [R0[0], R0[1], 0.08, 0.08]
        orbs = [orb1]
    C, r, PT = [], [], []
    for c, rr in zip(diag, dr):
        s = (c[0] + rng.normal(0, 0.01)) % 1
        C.append([s, s, s]); r.append(rr); PT.append((len(C) - 1, len(C) - 1, P))
    for o in orbs:
        x = (C0[o[0]] + rng.normal(0, 0.01, 3)) % 1
        i0 = len(C)
        C += [list(x), list(P @ x % 1), list(P @ P @ x % 1)]
        r += [R0[o[0]]] * 3
        PT += [(i0, i0 + 1, P), (i0 + 1, i0 + 2, P)]
    C, r = np.array(C), np.array(r)
    for _ in range(300):
        if not pair_gaps(C, r, window=2e-5): break
        r *= 0.98
    fb_slp.PTIES = PT
    C2, r2, worst, ok = fb_slp.slp(C, r, dirs, log=None)
    out = None
    if ok:
        out, _ = attempt(C2, r2, list(dirs), f"symdel{variant}-{seed}-{st}", log=lambda *a: None)
    print(f"[{time.time()-t0:.0f}s] {variant} start {st}: worst {worst:+.4e} -> {out}", flush=True)
    if out:
        print("SUCCESS", out, flush=True); break
