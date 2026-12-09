"""d=3 search, v2.  Diagnosis-driven.

v1 failed for every M at the line p = e2, i.e. the projection onto a COORDINATE PLANE.
Reason: projecting the 3-D rank-1 rule {j(1,k1,k2)/M} along e2 gives the 2-D rank-1 rule
{j(1,k2)/M}.  v1 optimised only the 3-D figure of merit, so the 2-D projections were poor.
This is the classical QMC issue of "good lattice points with good low-dimensional
projections": we need (1,k1), (1,k2) AND (k1,k2) all to be good 2-D rules.

Scaling argument says the family should work for M large enough:
    best possible mu  ~ sqrt(0.3849/(2M))  ~ M^{-1/2}       (hexagonal 2-D covering bound)
    best possible r   <  dmin/2 ~ (0.1768/(2M))^{1/3}       ~ M^{-1/3}   (sphere packing bound)
so mu/r ~ M^{-1/6} -> 0.  Slack GROWS with M.  Hence: push M up and fix the projections.

Objective (cheap, necessary):   need   max(Hmax/2, max_p mu_p)  <  r  <  dmin/2 .
Screen on that, then run the full Theorem A' verifier on survivors.
"""

import math
import random
import sys

import numpy as np

from horizon3d_v2 import dot, igcd, maxgap_mod1, primitive_vecs, torus_dmin, verify
from covrad import covering_radius

SMALL_P = [p for p in primitive_vecs(2.0)]


def frame(p):
    pn = math.sqrt(dot(p, p))
    ph = np.array(p, float) / pn
    tmp = np.array([1.0, 0, 0]) if abs(ph[0]) < 0.9 else np.array([0, 1.0, 0])
    e1 = tmp - tmp.dot(ph) * ph
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(ph, e1)
    return e1, e2


def proj_basis(p):
    """Integer generators of pi_p(Z^3), as 3-vectors (u, v ⊥ p) plus the fine vector."""
    from horizon3d_v2 import kernel_basis_for_projection
    return kernel_basis_for_projection(p)


def mu_fast(Carr, p, K=None):
    """Covering radius of pi_p(Ccal) in p^perp, exactly (Delaunay), not a slack bound.

    K is ignored; kept for call compatibility.  The old grid+Lipschitz version had additive
    slack (|b1|+|b2|)/(2K) of the same order as the margins being resolved, which caused
    passing candidates to be reported as failures (margin -0.069 at K=10 vs +0.002 at K=320
    for the same configuration).
    """
    e1, e2 = frame(p)
    u, v = proj_basis(p)
    b1 = (float(np.dot(u, e1)), float(np.dot(u, e2)))
    b2 = (float(np.dot(v, e1)), float(np.dot(v, e2)))
    T = np.stack([Carr @ e1, Carr @ e2], axis=1)
    return covering_radius(T, b1, b2)


def build(M, k1, k2, t):
    L = [(j % M / M, j * k1 % M / M, j * k2 % M / M) for j in range(M)]
    return L + [tuple((x + s) % 1.0 for x, s in zip(c, t)) for c in L]


def cheap_score(C, K=12):
    """Returns (feasible_margin, dmin, need) where need = max(Hmax/2, max mu_p)."""
    Carr = np.array(C)
    dm = torus_dmin(C)
    r_cap = dm / 2
    H, _ = 0.0, None
    for n in primitive_vecs(1.0 / (2 * 0.995 * r_cap)):
        nn = math.sqrt(dot(n, n))
        G = maxgap_mod1([dot(c, n) for c in C]) / nn
        H = max(H, G)
    # NB: no early exit.  An earlier version returned a -1.0 sentinel as soon as
    # need >= r_cap, which collapsed every candidate to the same score and made the
    # ranking meaningless -- all 'top' entries were ties.  Always return the graded margin
    # so near-misses are visible and rankable.
    need = H / 2
    for p in SMALL_P:
        need = max(need, mu_fast(Carr, p, K))
    return r_cap - need, dm, need


if __name__ == "__main__":
    random.seed(5)
    print("stage 1: screen (k1,k2) with a fixed generic shift, all three 2-D projections matter\n")
    cands = []
    for M in (23, 31, 41, 53, 61, 73, 89):
        t0 = (0.5, 0.31, 0.17)
        best = []
        for k1 in range(1, M):
            for k2 in range(k1, M):
                if igcd(k1, M) != 1 or igcd(k2, M) != 1:
                    continue
                C = build(M, k1, k2, t0)
                marg, dm, need = cheap_score(C, K=10)
                best.append((marg, k1, k2, dm, need))
        best.sort(reverse=True)
        print(f"M={M:3d} (m={2*M:3d}) top: " + ", ".join(
            f"(k={k1},{k2} margin={mg:+.4f})" for mg, k1, k2, _, _ in best[:3]))
        for mg, k1, k2, dm, need in best[:2]:
            cands.append((M, k1, k2))

    print("\nstage 2: optimise the shift t for the best (M,k1,k2)\n")
    finals = []
    for (M, k1, k2) in cands:
        bestc = None
        for it in range(150):
            t = (random.random(), random.random(), random.random())
            C = build(M, k1, k2, t)
            mg, dm, need = cheap_score(C, K=10)
            if bestc is None or mg > bestc[0]:
                bestc = (mg, t, dm, need)
        mg, t, dm, need = bestc
        print(f"M={M:3d} k=({k1},{k2}) m={2*M:3d}: margin={mg:+.5f}  dmin={dm:.5f}  need={need:.5f}")
        finals.append((mg, M, k1, k2, t, dm, need))

    finals.sort(reverse=True)
    print("\nstage 3: full Theorem A' verification of the best candidates\n")
    for (mg, M, k1, k2, t, dm, need) in finals[:4]:
        if mg <= 0:
            continue
        r = (need + dm / 2) / 2
        C = build(M, k1, k2, t)
        ok, rep = verify(C, r, K=12)
        print(f"M={M} k=({k1},{k2}) m={2*M} r={r:.5f}: ok={ok} | {rep.get('fail', rep)}")
        if ok:
            print("   t =", t)
            break
