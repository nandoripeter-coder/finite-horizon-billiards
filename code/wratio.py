"""RATIO for balls of UNEQUAL radii: the weighted figure of merit.

Write every radius as r_i = rho * s_i with the shape ratios s fixed and rho a single free
scale.  Then, exactly as in the equal-radius case, everything is scale-free:

    rho_max(C,s) = min_{i!=j} |c_i - c_j|_T / (s_i + s_j)         [disjointness]
    rho_p(C,s)   = max_x min_i |x - pi_p(c_i)| / s_i              [covering of p^perp]
    RATIO'       = max_p rho_p / rho_max,      feasible iff < 1.

With all s_i = 1 this is exactly `fastratio`'s RATIO = max_p 2 mu_p / dmin, which is the
self-test at the bottom of this file: `wcovrad` and `_covrad_pre` are then two completely
different algorithms for the same number and must agree.

Why a new covering routine
--------------------------
For equal disks the covering radius is the largest Delaunay circumradius, which is what
`_covrad_pre` computes.  That is false for unequal disks: the relevant diagram is the
MULTIPLICATIVELY weighted (Apollonius) one, whose cells have circular-arc boundaries and
whose vertices are not circumcentres.  So instead of a combinatorial construction, `wcovrad`
brackets rho_p by branch and bound on the fundamental cell:

    f(x) = min_i |x - q_i| / s_i    is Lipschitz with constant 1/s_min,

so over a cell of circumradius R,  f <= f(centre) + R/s_min.  Subdividing the cell with the
largest upper bound closes the bracket from both sides, giving a rigorous interval for rho_p
rather than a grid sample.  Grid sampling alone would only give a lower bound, and the
Lipschitz slack at a usable grid spacing is ~15% of rho_p -- useless (see the arithmetic in
our internal notes).

A' still applies unchanged
--------------------------
The A' transference bound bounds the covering radius of pi_p(Z^3) alone, so a direction is
safe as soon as (d-1)/(2 lambda_1(Z^3 cap p^perp)) < r_max = rho_max * max(s).  Adding
interstitials leaves rho_max and max(s) untouched, so **the set of directions that must be
checked is identical to the equal-radius one**.  Interstitials are free in that sense too.
"""

import heapq
import math
import sys

import numpy as np

from fastratio import _OFFS2, _covrad_pre, torus_dmin_fast


def rho_max(C, s):
    """min |c_i-c_j|_T / (s_i+s_j); 0.0 if two centres coincide."""
    C = np.asarray(C, float)
    s = np.asarray(s, float)
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)                               # torus, no magnitude filter (trap 4)
    dist = np.sqrt((D ** 2).sum(-1))
    denom = s[:, None] + s[None, :]
    np.fill_diagonal(dist, np.inf)
    return float((dist / denom).min())


def _sites(C, s, d):
    """Projected sites in the plane, with their translates, plus matching weights."""
    F = np.asarray(C, float) @ d.A.T               # lattice coords of pi_p(Z^3)
    F -= np.floor(F)
    T = (F[:, None, :] + _OFFS2[None, :, :]).reshape(-1, 2)
    return T @ d.B.T, np.repeat(np.asarray(s, float), len(_OFFS2))


def wcovrad(C, s, d, tol=1e-8, cutoff=None, maxcells=400000, return_arg=False):
    """Rigorous bracket [lo, hi] for rho_p = max_x min_i |x - pi_p(c_i)|/s_i.

    Invariant: a cell is discarded only once its Lipschitz upper bound is <= lo + tol, so
    every discarded point has f <= lo + tol.  Hence on return the true rho_p lies in
    [lo, lo+tol] and `hi` is sound.  Pruning at lo+tol rather than at lo matters: these
    configurations are highly symmetric, f has plateaus, and pruning at lo subdivides an
    entire plateau to full depth -- 4^k cells for no information.

    cutoff: abort early and return a bracket whose `hi` is below it, as soon as that is
    proved -- the caller is taking a max over directions and does not care about this one.
    """
    P, w = _sites(C, s, d)
    smin = float(np.min(s))
    b1, b2 = d.B[:, 0], d.B[:, 1]
    n1, n2 = float(np.linalg.norm(b1)), float(np.linalg.norm(b2))

    def f(pts):
        """f at each row of pts (k,2) -> (k,)."""
        D = pts[:, None, :] - P[None, :, :]
        return np.min(np.sqrt((D ** 2).sum(-1)) / w[None, :], axis=1)

    def bound(t, hw):
        """(value at centre, upper bound) for the cell at lattice corner t, half-widths hw."""
        ctr = ((t + hw) @ d.B.T)[None, :]
        v = float(f(ctr)[0])
        R = hw[0] * n1 + hw[1] * n2                # circumradius of the cell, generously
        return v, v + R / smin

    # start from a 4x4 subdivision so the first bounds are not hopeless
    lo, heap, ncell, arg = 0.0, [], 0, None
    k0 = 4
    for i in range(k0):
        for j in range(k0):
            t = np.array([i / k0, j / k0])
            hw = np.array([0.5 / k0, 0.5 / k0])
            v, hi = bound(t, hw)
            if v > lo:
                lo, arg = v, (t + hw) @ d.B.T
            heapq.heappush(heap, (-hi, ncell, t, hw))
            ncell += 1

    while heap:
        nhi, _, t, hw = heap[0]
        hi = -nhi
        if hi <= lo + tol:
            return (lo, lo + tol, arg) if return_arg else (lo, lo + tol)
        if cutoff is not None and hi < cutoff:
            return (lo, hi, arg) if return_arg else (lo, hi)
        if ncell > maxcells:
            return (lo, hi, arg) if return_arg else (lo, hi)   # LOOSE: treat as truncated
        heapq.heappop(heap)
        h2 = hw / 2.0
        for di in (0, 1):
            for dj in (0, 1):
                tc = t + np.array([di * hw[0], dj * hw[1]])
                v, chi = bound(tc, h2)
                if v > lo:
                    lo, arg = v, (tc + h2) @ d.B.T
                if chi > lo + tol:                 # else the cell holds nothing new
                    heapq.heappush(heap, (-chi, ncell, tc, h2))
                    ncell += 1
    return (lo, lo + tol, arg) if return_arg else (lo, lo + tol)


def wratio(C, s, dirs, tol=1e-9, verbose=False, return_arg=False):
    """(RATIO', worst p, rho_max). Feasible iff RATIO' < 1.

    return_arg also gives the deep hole of the worst direction, as (2-D point, _Dir) -- the
    counterexample that insertion should be aimed at.
    """
    rm = rho_max(C, s)
    if rm <= 0:
        raise ValueError("coincident centres: rho_max = 0")
    best, bp, ba = 0.0, None, None
    for i, d in enumerate(dirs):
        d.build_projection()
        lo, hi, a = wcovrad(C, s, d, tol=tol, cutoff=best, return_arg=True)
        if lo > best:
            best, bp, ba = lo, tuple(int(x) for x in d.p), (a, d)
            if verbose:
                print(f"    [{i}] new worst {tuple(int(x) for x in d.p)} "
                      f"rho_p={lo:.9f} RATIO'={lo/rm:.6f}", flush=True)
    if return_arg:
        return best / rm, bp, rm, ba
    return best / rm, bp, rm


# ------------------------------------------------------------------ self-test

def _selftest():
    """All s_i = 1 must reproduce _covrad_pre (Delaunay) and dmin/2, by two other routes."""
    from fastratio import DirectionSet
    from lowerbound import fcc

    print("SELF-TEST: s == 1 must reduce to the equal-radius case.")
    ok = True
    for n in (2, 3):
        C = fcc(n)
        s = np.ones(len(C))
        dm = torus_dmin_fast(C)
        rm = rho_max(C, s)
        d1 = abs(rm - dm / 2)
        print(f"\n  fcc n={n}: rho_max={rm:.12f}  dmin/2={dm/2:.12f}  diff={d1:.2e}")
        ok &= d1 < 1e-12
        ds = DirectionSet(dm / 2, C=C, budget_mb=1400.0)
        # compare on a spread of directions, including the known binding ones
        idx = list(range(0, len(ds.dirs), max(1, len(ds.dirs) // 40)))[:40]
        worst = 0.0
        for i in idx:
            d = ds.dirs[i]
            d.build_projection()
            mu = _covrad_pre(C, d)
            lo, hi = wcovrad(C, s, d, tol=1e-9)
            err = max(abs(lo - mu), abs(hi - mu))
            worst = max(worst, err)
            if err > 1e-6:
                print(f"    MISMATCH p={tuple(int(x) for x in d.p)} "
                      f"Delaunay={mu:.10f} bnb=[{lo:.10f},{hi:.10f}]")
                ok = False
        print(f"    max |bnb - Delaunay| over {len(idx)} directions: {worst:.2e}")
        ok &= worst < 1e-6
    print("\nSELF-TEST", "PASSED" if ok else "FAILED")
    return ok


if __name__ == "__main__":
    sys.exit(0 if _selftest() else 1)


def check_set(ds, C, s, rho_used, tol=1e-12):
    """Assert that `ds` is A'-complete for the UNEQUAL-radius configuration (C,s) at rho_used.

    The unequal-radius reduction (our internal notes) says: build the ordinary
    equal-radius A' set for the LARGEST-ball sub-configuration at the largest radius, because if
    those balls already cover pi_p then adding smaller ones only helps.  Sound -- but it carries
    preconditions that were previously satisfied by luck rather than by construction:

      (A) the set must be built at the radius ACTUALLY USED.  Strict disjointness forces
          rho < rho_max, and hcap = CT/r GROWS as r shrinks, so a set built at rho_max can be
          too small for the rho one actually uses.  For the current candidate the admissible
          window is nonempty by only 0.034%.
      (B) the largest radius is rho_used * max(s), which must be >= the radius the set was
          built at.  These coincide today only because the interstitials are designed to touch
          exactly; an orbit that pushed rho_max down would break it silently.
      (C) the gaps G_n must not exceed those assumed when the caps were computed.  The
          largest-ball sub-configuration has the widest gaps, hence the most generous caps, so
          building from it is the conservative choice -- but it still has to be checked.

    `_branch_and_bound` guards the equal-radius path with `ds.check`; the unequal-radius path
    goes through `wratio`, which never called it.  This closes that.
    """
    s = np.asarray(s, float)
    r_actual = float(rho_used) * float(s.max())
    if ds.r > r_actual + tol:
        raise ValueError(
            f"(A/B) direction set built at r={ds.r:.12f} but the largest ball is "
            f"rho_used*max(s)={r_actual:.12f}. hcap=CT/r grows as r shrinks, so this set is "
            f"TOO SMALL: it omits directions with lambda_1 in (CT/{ds.r:.6f}, CT/{r_actual:.6f}]. "
            f"Rebuild at the radius actually used.")
    big = np.asarray(C, float)[s >= s.max() - 1e-12]
    ds.check(big)                                   # (C), and raises with the offending n
    return True
