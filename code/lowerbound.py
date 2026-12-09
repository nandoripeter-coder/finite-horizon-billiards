"""Lower bounds on RATIO, hence on the number of spheres m.  PLAN-next item (3).

Two bounds, both proved in our internal notes, both expressed in the r-independent
figure of merit RATIO = max_p mu_p / (dmin/2) so that they are directly comparable with
what optimise3d.py reports.  Feasibility needs RATIO < 1.

  (B1) counting        RATIO >= 2 * 2^(1/3) * 3^(-3/4) * m^(-1/6)          [C-free]
       Kershner's thinnest planar covering against the densest sphere packing, in the
       single direction p = (1,0,0).

  (B2) gap             RATIO >= max_n G_n(C) / dmin(C),  G_n = maxgap{<c,n>}/|n|  [per C]
       A gap in the n-heights is a slab containing no ball: every line in it is free.
       Universally max_n G_n >= 1/m, giving RATIO >= 2^(-1/6) m^(-2/3), weaker than B1.

B1 is the one that bounds m.  B2 does not (it is weaker as m -> infinity) but it is a
*sound* lower-bound screen for a given C -- unlike the four failed proxies of
result-d3-family-refuted.md it is a proved bound, not a correlate -- and it costs O(m #n)
with no covering radius at all.  Note fastratio uses the same G_n in the opposite
direction, as an upper bound on mu_p; here it is a lower bound.

Run:  python3 -u code/lowerbound.py
"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))

import math
import sys

import numpy as np

from horizon3d_v2 import igcd, primitive_vecs
from fastratio import DirectionSet, fast_ratio, torus_dmin_fast

THETA2 = 2 * math.pi / math.sqrt(27)      # Kershner 1939, thinnest covering of the plane
DELTA3 = math.pi / math.sqrt(18)          # Hales, densest sphere packing of R^3
DELTA2 = math.pi / math.sqrt(12)          # Thue, densest circle packing of the plane


# ------------------------------------------------------------------ the C-free bounds

def dmin_max(m, d=3):
    """Largest possible min distance of m points in T^d, from the packing density."""
    if d == 3:
        return (math.sqrt(2) / m) ** (1 / 3)          # 8 r^3 <= sqrt(2)/m
    if d == 2:
        return (2 / (math.sqrt(3) * m)) ** (1 / 2)    # 4 r^2 <= 2/(sqrt3 m)
    raise ValueError(d)


def mu_floor(m, pnorm=1.0):
    """Smallest possible covering radius of the projection along primitive p.

    pi_p(Z^3) has covolume 1/|p|, so the projected set has density m|p| per unit area;
    Kershner then forces m|p| pi mu^2 >= THETA2.
    """
    return math.sqrt(THETA2 / (math.pi * m * pnorm))


def ratio_floor(m):
    """(B1) C-free lower bound on RATIO for m spheres in T^3."""
    return 2 * mu_floor(m) / dmin_max(m)


def ratio_floor_2d(m):
    """The d=2 analogue: 1D projection, maxgap >= 1/(m|p|), against Thue."""
    return 2 * (1 / (2 * m)) / dmin_max(m, d=2)


def min_m(d=3):
    """Smallest m not excluded by the counting bound."""
    f = ratio_floor if d == 3 else ratio_floor_2d
    m = 1
    while f(m) >= 1.0:
        m += 1
    return m


# ------------------------------------------------------------------ the per-C bound

def gap_bound(C, hcap=16.0, ns=None):
    """(B2) max over primitive n, |n| <= hcap, of G_n = maxgap{<c,n> mod 1}/|n|.

    Returns (bound_on_RATIO, best n, G_n, dmin).  Any n with G_n >= dmin is a proof that
    C fails, exhibiting a free *plane*, not merely a free line.
    """
    C = np.asarray(C, float) % 1.0
    if ns is None:
        ns = primitive_vecs(hcap)
    N = np.array(ns, float)
    V = C @ N.T
    V -= np.floor(V)
    V.sort(axis=0)
    g = np.diff(V, axis=0).max(axis=0)
    g = np.maximum(g, V[0] + 1.0 - V[-1])
    G = g / np.linalg.norm(N, axis=1)
    i = int(np.argmax(G))
    dm = torus_dmin_fast(C)
    return G[i] / dm, ns[i], G[i], dm


# ------------------------------------------------------------------ validation

def check_config(tag, C, hcap=16.0, verbose=True):
    """Adversarial check: every bound here must hold for a real configuration.

    A violation means a constant or a projection convention in THIS file is wrong -- the
    measurement side (fastratio) has been checked against brute force separately.
    """
    C = np.asarray(C, float) % 1.0
    m = len(C)
    dm = torus_dmin_fast(C)
    fails = []

    if dm > dmin_max(m) * (1 + 1e-9):
        fails.append(f"dmin {dm:.6f} exceeds the packing bound {dmin_max(m):.6f}")

    ds = DirectionSet(dm / 2, C=C, budget_mb=1400.0)
    rt, p, dm2, active = fast_ratio(C, ds, return_active=True)
    if rt < ratio_floor(m) * (1 - 1e-9):
        fails.append(f"RATIO {rt:.6f} below the counting floor {ratio_floor(m):.6f}")

    # every evaluated direction must clear its own Kershner floor
    worst_ex = math.inf
    for mu, q in active:
        fl = mu_floor(m, math.sqrt(sum(x * x for x in q)))
        if mu < fl * (1 - 1e-9):
            fails.append(f"mu_{q} = {mu:.6f} below its floor {fl:.6f}")
        worst_ex = min(worst_ex, mu / fl)

    gb, ngb, Gn, _ = gap_bound(C, hcap)
    if rt < gb * (1 - 1e-9):
        fails.append(f"RATIO {rt:.6f} below the gap bound {gb:.6f} at n={ngb}")

    if verbose:
        print(f"[{tag}] m={m}  dmin={dm:.6f} (max possible {dmin_max(m):.6f}, "
              f"{100*dm/dmin_max(m):.1f}% of it)")
        print(f"[{tag}]   RATIO            = {rt:.4f}   worst p = {p}")
        print(f"[{tag}]   B1 counting floor= {ratio_floor(m):.4f}   "
              f"(RATIO is {rt/ratio_floor(m):.2f}x the floor)")
        print(f"[{tag}]   B2 gap bound     = {gb:.4f}   at n = {ngb}, G_n = {Gn:.5f}   "
              f"(explains {100*gb/rt:.0f}% of RATIO)")
        print(f"[{tag}]   tightest direction sits at {worst_ex:.2f}x its Kershner floor "
              f"({len(active)} evaluated)")
        # exact multiplicative split of RATIO/floor into covering loss x packing loss
        mu_max = rt * dm / 2
        pn = math.sqrt(sum(x * x for x in p)) if p else 1.0
        print(f"[{tag}]   decomposition: RATIO/floor = {rt/ratio_floor(m):.3f} = "
              f"covering {mu_max/mu_floor(m, pn):.3f}x  *  packing {dmin_max(m)/dm:.3f}x")
        print(f"[{tag}]   {'ALL BOUNDS HOLD' if not fails else 'VIOLATIONS: ' + '; '.join(fails)}")
    return rt, fails


def fcc(n):
    """4n^3 FCC points in T^3.  dmin = 1/(n sqrt 2), which ATTAINS dmin_max exactly:
    these m are the only ones where a configuration can spend nothing on packing loss."""
    P = []
    for i in range(n):
        for j in range(n):
            for k in range(n):
                for s in ((0, 0, 0), (.5, .5, 0), (.5, 0, .5), (0, .5, .5)):
                    P.append(((i + s[0]) / n, (j + s[1]) / n, (k + s[2]) / n))
    return np.array(P)


def selftest(trials=8, m=12, hcap=7.0, seed=0):
    """Randomised falsification of Corollary 1.1 and of the Kershner floor.

    The A' set is built at a capped hcap, so `fast_ratio` is a max over a SUBSET and is only
    a lower bound on the true RATIO -- fine here, since the claim being tested is that it
    still dominates the gap bound taken over the SAME capped set of normals.  Testing a
    lower bound against a lower bound is the conservative direction: a violation is real.
    """
    rng = np.random.default_rng(seed)
    ns = primitive_vecs(hcap)
    bad = 0
    for t in range(trials):
        C = rng.random((m, 3))
        dm = torus_dmin_fast(C)
        ds = DirectionSet(dm / 2, hcap=hcap, C=C, budget_mb=1400.0)
        rt, p, _, active = fast_ratio(C, ds, return_active=True)
        gb, ngb, Gn, _ = gap_bound(C, ns=ns)
        ok_gap = rt >= gb * (1 - 1e-9)
        ok_ker = all(mu >= mu_floor(m, math.sqrt(sum(x * x for x in q))) * (1 - 1e-9)
                     for mu, q in active)
        ok_pack = dm <= dmin_max(m) * (1 + 1e-9)
        if not (ok_gap and ok_ker and ok_pack):
            bad += 1
        print(f"    trial {t}: dmin={dm:.4f} RATIO>={rt:.4f} gap={gb:.4f} (n={ngb}) "
              f"#eval={len(active)}  "
              f"{'ok' if ok_gap and ok_ker and ok_pack else 'VIOLATION'}"
              f"{'' if ok_gap else ' [gap]'}{'' if ok_ker else ' [kershner]'}"
              f"{'' if ok_pack else ' [packing]'}")
    print(f"    {trials - bad}/{trials} random configurations satisfy every bound")
    return bad


def main():
    print("Constants: theta_2 = %.6f  delta_3 = %.6f  delta_2 = %.6f"
          % (THETA2, DELTA3, DELTA2))
    print()
    print("(B1) C-free counting floor on RATIO, d=3")
    for m in (1, 2, 3, 5, 10, 20, 43, 80, 120, 200, 1000, 10 ** 6):
        print(f"    m = {m:>7}   RATIO >= {ratio_floor(m):.4f}"
              f"   (needs r >= {mu_floor(m):.5f}, packing allows r <= {dmin_max(m)/2:.5f})")
    print(f"    smallest m not excluded, d=3: m >= {min_m(3)}")
    print(f"    smallest m not excluded, d=2: m >= {min_m(2)}   "
          f"(the d=2 solution has m=15, floor {ratio_floor_2d(15):.4f})")
    print()

    # d=2 sanity: the certified 15-disk solution must clear its own floor.
    m2 = 15
    C2 = np.array([[(j % m2) / m2, (4 * j % m2) / m2] for j in range(m2)])
    d2 = min(min(math.hypot(*(np.abs(C2[i] - C2[j] + 0.5) % 1.0 - 0.5))
                 for j in range(m2) if j != i) for i in range(m2))
    print(f"d=2 certificate: dmin = {d2:.6f} (max possible {dmin_max(m2, 2):.6f}), "
          f"r = 0.13, RATIO = {2*0.13/d2:.4f} at r_max"
          f"  >= floor {ratio_floor_2d(m2):.4f}: "
          f"{'OK' if 2*0.13/d2 >= ratio_floor_2d(m2) else 'VIOLATION'}")
    print()

    # FCC at m = 4n^3 attains the packing bound exactly, so its RATIO is pure covering loss.
    # Heppes 1960 / result-d3-no-lattice.md: a lattice can never work, so these MUST be >= 1
    # -- an independent check of that theorem, and of the sign conventions here.
    for n in (2, 3):
        Cf = fcc(n)
        print(f"FCC n={n} (m={len(Cf)}, packing-optimal):")
        check_config(f"fcc{n}", Cf)
        print()

    print("randomised falsification (m=12, hcap=7):")
    selftest()
    print()

    for tag, path in (("m80c", "results/opt3d-best-m80c.npz"),
                      ("m120", "results/opt3d-best-m120.npz")):
        try:
            z = np.load(ROOT + "/" + path)
        except FileNotFoundError:
            continue
        print(f"--- {path}  (recorded RATIO {float(z['ratio']):.4f}, "
              f"exact={bool(z['exact'])}) ---")
        check_config(tag, z["C"])
        print()


if __name__ == "__main__":
    main()
