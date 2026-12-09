"""d=3 search v3.  Three-phase, with a screen wide enough to see the binding directions.

What v2 taught us (all verified, see results/):
  * projections do NOT collapse -- all m translates stay distinct in every direction;
  * dmin reaches 0.96x the Kepler bound, so the packing side is essentially optimal;
  * the binding constraint is the LINE conditions at moderate |p|, not the hyperplane ones
    (H/2 ~ 0.005 vs mu ~ 0.11 at M=53), and not |p| <= 2 either: the best M=53 candidate
    screens at +0.0045 on |p| <= 2 but fails at p = (11,-5,3), |p| ~ 12.4.
So the screen must reach well past |p| = 2, and the shift must be optimised against the
directions that actually bind.

Family generalised to c cosets:   C = union_{i<c} (L + t_i),  t_0 = 0,  m = c*M.
c = 2 keeps dmin high; c = 3 trades dmin for better covering.  Let the search choose.

Phase A  cheap screen  |p| <= 2   over all (k1,k2)          -> shortlist
Phase B  medium screen |p| <= 5   over many random shifts    -> best few
Phase C  full Theorem A' verification
"""

import math
import random
import sys
import time

import numpy as np

from covrad import covering_radius
from horizon3d_v2 import (dot, igcd, maxgap_mod1, primitive_vecs, torus_dmin, verify)
from search3d_v2 import frame, proj_basis

P_CHEAP = primitive_vecs(2.0)
P_MED = primitive_vecs(5.0)


def mu_dir(Carr, p, tiles=2):
    e1, e2 = frame(p)
    u, v = proj_basis(p)
    b1 = (float(np.dot(u, e1)), float(np.dot(u, e2)))
    b2 = (float(np.dot(v, e1)), float(np.dot(v, e2)))
    T = np.stack([Carr @ e1, Carr @ e2], axis=1)
    return covering_radius(T, b1, b2, tiles=tiles)


def build(M, k1, k2, shifts):
    L = [(j % M / M, j * k1 % M / M, j * k2 % M / M) for j in range(M)]
    out = list(L)
    for s in shifts:
        out += [tuple((x + si) % 1.0 for x, si in zip(c, s)) for c in L]
    return out


def score(C, plist, tiles=2):
    Carr = np.array(C)
    dm = torus_dmin(C)
    r_cap = dm / 2
    H = 0.0
    for n in primitive_vecs(1.0 / (2 * 0.995 * r_cap)):
        H = max(H, maxgap_mod1([dot(c, n) for c in C]) / math.sqrt(dot(n, n)))
    need = H / 2
    worst = None
    for p in plist:
        mu = mu_dir(Carr, p, tiles)
        if mu > need:
            need, worst = mu, p
    return r_cap - need, dm, need, worst


if __name__ == "__main__":
    random.seed(17)
    T0 = time.time()
    shortlist = []
    print("PHASE A: cheap screen |p| <= 2\n", flush=True)
    for c in (2, 3):
        for M in (53, 61, 73, 89):
            base = [(0.5, 0.31, 0.17), (0.23, 0.71, 0.44)][:c - 1]
            best = []
            for k1 in range(1, M):
                for k2 in range(k1, M):
                    if igcd(k1, M) != 1 or igcd(k2, M) != 1:
                        continue
                    mg, dm, need, w = score(build(M, k1, k2, base), P_CHEAP, tiles=1)
                    best.append((mg, k1, k2))
            best.sort(reverse=True)
            print(f"  c={c} M={M:3d} (m={c*M:3d}) top: " + ", ".join(
                f"({k1},{k2}):{mg:+.4f}" for mg, k1, k2 in best[:3]), flush=True)
            shortlist += [(c, M, k1, k2) for mg, k1, k2 in best[:3]]

    print(f"\nPHASE B: medium screen |p| <= 5, optimising shifts   [{time.time()-T0:.0f}s]\n", flush=True)
    finals = []
    for (c, M, k1, k2) in shortlist:
        bestc = None
        for it in range(60):
            shifts = [tuple(random.random() for _ in range(3)) for _ in range(c - 1)]
            mg, dm, need, w = score(build(M, k1, k2, shifts), P_MED, tiles=1)
            if bestc is None or mg > bestc[0]:
                bestc = (mg, shifts, dm, need, w)
        mg, shifts, dm, need, w = bestc
        finals.append((mg, c, M, k1, k2, shifts, dm, need))
        print(f"  c={c} M={M:3d} k=({k1},{k2}) m={c*M:3d}: margin={mg:+.5f} "
              f"dmin={dm:.5f} need={need:.5f} worst_p={w}", flush=True)

    finals.sort(reverse=True)
    print(f"\nPHASE C: full Theorem A' verification   [{time.time()-T0:.0f}s]\n", flush=True)
    for (mg, c, M, k1, k2, shifts, dm, need) in finals[:6]:
        if mg <= 0:
            print(f"  c={c} M={M} k=({k1},{k2}): margin {mg:+.5f} <= 0, skipping", flush=True)
            continue
        r = (need + dm / 2) / 2
        ok, rep = verify(build(M, k1, k2, shifts), r)
        print(f"  c={c} M={M} k=({k1},{k2}) m={c*M} r={r:.6f}: ok={ok} | "
              f"{rep.get('fail', rep)}", flush=True)
        if ok:
            print("\n*** VERIFIED ***")
            print(f"    M={M} k=({k1},{k2}) c={c} m={c*M} r={r!r}")
            print(f"    shifts={shifts!r}")
            break
    print(f"\ndone [{time.time()-T0:.0f}s]", flush=True)
