"""Covering certificates as a KD-TREE instead of a quadtree.

Why.  The cell of pi_p(Z^3) is extremely elongated for most directions -- aspect ratio 2408 at
|p|=53 (`code/certify.py`'s Plane gives the Gram matrix; the eigenvalues differ by that much).
A disk of radius r cannot span a box longer than 2r, so the long side must be subdivided to
below 2r.  A QUADtree splits both axes at every node, so it splits the short side just as often,
squaring work that should be linear: 4096 = 4^6 leaves for directions whose margin is loose
(mu_p/r ~ 0.17).

A kd-tree splits ONE axis per node -- the longer one, in the metric of the Gram matrix -- so an
aspect ratio A costs ~A leaves rather than ~A^2.  The tiling argument the consumer needs is if
anything easier than the quadtree's: two children tile their parent.

    ('leaf', i, j, k)          -- this box is inside disk i translated by (j,k)
    ('split', axis, lo, hi)    -- axis 0 splits x at the midpoint, axis 1 splits y

Run: python3 -u code/certify_kd.py   (compares against the quadtree)
"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))

import sys
from fractions import Fraction as F

from certify import Plane, reduced_coords


def certify_kd(plane, centres, radii, max_depth=40, window=2):
    """Certify the unit cell [0,1]^2 of the projected lattice, splitting the longer axis."""
    sites = []
    for i, (c, r) in enumerate(zip(centres, radii)):
        a, b = reduced_coords(plane, c)
        r2 = F(r) * F(r)
        for j in range(-window, window + 1):
            for k in range(-window, window + 1):
                sites.append((a + j, b + k, r2, i, j, k,
                              float(a) + j, float(b) + k, float(r) ** 2))
    g11f, g12f, g22f = float(plane.g11), float(plane.g12), float(plane.g22)

    def n2f(da, db):
        return g11f * da * da + 2 * g12f * da * db + g22f * db * db

    fails = [0]

    def rec(a0, a1, b0, b1, depth):
        ca, cb = (float(a0) + float(a1)) / 2, (float(b0) + float(b1)) / 2
        order = sorted(range(len(sites)),
                       key=lambda idx: n2f(ca - sites[idx][6], cb - sites[idx][7]))
        for idx in order[:12]:
            sa, sb, r2, i, j, k = sites[idx][:6]
            if (plane.norm2(a0 - sa, b0 - sb) < r2 and plane.norm2(a1 - sa, b0 - sb) < r2
                    and plane.norm2(a0 - sa, b1 - sb) < r2
                    and plane.norm2(a1 - sa, b1 - sb) < r2):
                return ('leaf', i, j, k), 1
        if depth >= max_depth:
            fails[0] += 1
            return None, 0
        # split the axis that is longer IN THE GRAM METRIC -- this is the whole point
        wa = float(a1 - a0) ** 2 * g11f
        wb = float(b1 - b0) ** 2 * g22f
        if wa >= wb:
            am = (a0 + a1) / 2
            lo, nl = rec(a0, am, b0, b1, depth + 1)
            hi, nh = rec(am, a1, b0, b1, depth + 1)
            axis = 0
        else:
            bm = (b0 + b1) / 2
            lo, nl = rec(a0, a1, b0, bm, depth + 1)
            hi, nh = rec(a0, a1, bm, b1, depth + 1)
            axis = 1
        if lo is None or hi is None:
            return None, nl + nh
        return ('split', axis, lo, hi), nl + nh

    t, n = rec(F(0), F(1), F(0), F(1), 0)
    return (t, n) if t is not None else (None, fails[0])


if __name__ == "__main__":
    import time
    import numpy as np
    from certify import certify_tree
    z = np.load(ROOT + "/results/best-m320-rat300.npz")
    D = int(z["D"])
    C = [tuple(F(int(round(x * D)), D) for x in c) for c in z["C"]]
    r = F(759, 10000)
    R = [r] * len(C)
    print("%-14s %8s %10s %10s %9s" % ("p", "|p|", "quadtree", "kd-tree", "saving"))
    import math
    tq = tk = 0
    for p in ((0, 0, 1), (1, 1, 1), (2, 1, 3), (5, 3, 1), (11, 7, 3), (23, 17, 9),
              (31, 23, 11), (41, 29, 17), (53, 37, 23)):
        pl = Plane(p)
        _, nq = certify_tree(pl, C, R, max_depth=15, window=2)
        _, nk = certify_kd(pl, C, R, window=2)
        tq += nq
        tk += nk
        print("%-14s %8.1f %10d %10d %8.1fx"
              % (str(p), math.sqrt(sum(x * x for x in p)), nq, nk, nq / max(1, nk)))
    print("%-14s %8s %10d %10d %8.1fx" % ("TOTAL", "", tq, tk, tq / max(1, tk)))


# ---------------------------------------------------------------- reduced planes

def gauss_reduce_basis(u, v, p):
    """Lagrange-Gauss reduce the integer basis (u,v) of Z^3 cap p^perp's dual side.

    `certify.Plane` completes p to a basis and uses (u,v) RAW.  fastratio._Dir reduces its
    basis (`_gauss_reduce`) but certify.Plane does not, so the cell in lattice coordinates is
    wildly skew: g11 = 44.5 against g22 = 0.897 for p = (41,29,17).  Every box the certifier
    tries is then a bad shape, and both the quadtree and the kd-tree pay for it.

    Reduction changes neither the lattice nor det(p,u,v) = +-1, which is what Check.lean
    verifies, so the emitted certificate stays sound.
    """
    import math

    def dot3(a, b):
        return sum(x * y for x, y in zip(a, b))

    pp = dot3(p, p)

    def g(a, b):   # the projected inner product, times pp (integers)
        return dot3(a, b) * pp - dot3(a, p) * dot3(b, p)

    u, v = list(u), list(v)
    for _ in range(200):
        if g(u, u) > g(v, v):
            u, v = v, u
        q = g(u, v) / g(u, u) if g(u, u) else 0
        n = int(round(q))
        if n == 0:
            break
        v = [v[i] - n * u[i] for i in range(3)]
    return tuple(u), tuple(v)


class ReducedPlane(Plane):
    def __init__(self, p):
        Plane.__init__(self, p)
        u, v = gauss_reduce_basis(self.u, self.v, self.p)
        from certify import _det3
        if abs(_det3(self.p, u, v)) == 1:
            self.u, self.v = u, v
            pp = F(sum(x * x for x in self.p))
            du = F(sum(a * b for a, b in zip(self.u, self.p)))
            dv = F(sum(a * b for a, b in zip(self.v, self.p)))
            self.g11 = F(sum(x * x for x in self.u)) - du * du / pp
            self.g12 = F(sum(a * b for a, b in zip(self.u, self.v))) - du * dv / pp
            self.g22 = F(sum(x * x for x in self.v)) - dv * dv / pp
