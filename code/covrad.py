"""Covering radius of a periodic point set in a 2-D flat torus, via Delaunay.

The grid+Lipschitz bound previously used converges only as O(1/K): its additive slack term
(|b1|+|b2|)/(2K) was the same order as the margins we are trying to resolve, and it caused
the d=3 search to reject candidates that in fact pass.  (Measured: a configuration reported
at margin -0.069 with K=10 has margin +0.002 at K=320.)

Here instead: the covering radius of a point set S + Lambda equals the largest circumradius
among Delaunay triangles of the periodic set.  Tile the fundamental domain 5x5, take the
Delaunay triangulation, and keep triangles whose circumcentre lies in the central cell.
That is exact (up to floating point), not a bound, and costs one triangulation.

`covering_radius_grid` is kept as an independent slow-but-rigorous cross-check.
"""

import math

import numpy as np
from scipy.spatial import Delaunay


def _gauss_reduce(b1, b2):
    """Lagrange-Gauss reduction of a 2-D basis (numpy vectors)."""
    for _ in range(1000):
        if b1 @ b1 > b2 @ b2:
            b1, b2 = b2, b1
        q = round(float(b1 @ b2) / float(b1 @ b1))
        if q == 0:
            return b1, b2
        b2 = b2 - q * b1
        if b2 @ b2 >= b1 @ b1:
            return b1, b2
    return b1, b2


def covering_radius(T, b1, b2, tiles=2):
    """Covering radius of  T + Z b1 + Z b2  in the plane.  T: (m,2) array; b1,b2: 2-vectors."""
    # Gauss-reduce the basis FIRST.  Without this a skew basis (which is the normal case for
    # large |p|: covolume 1/|p| with wildly unequal b1,b2) makes the tiled region a long thin
    # sliver, Delaunay degenerates, and no circumcentre lands in the central cell -> inf.
    b1, b2 = _gauss_reduce(np.array(b1, float), np.array(b2, float))
    B = np.array([b1, b2], float).T                      # columns are basis vectors
    if abs(np.linalg.det(B)) < 1e-14:
        return float("inf")
    Tc = np.linalg.solve(B, np.asarray(T, float).T).T     # lattice coords
    Tc = Tc - np.floor(Tc)                                # into [0,1)^2
    offs = np.array([(i, j) for i in range(-tiles, tiles + 1)
                     for j in range(-tiles, tiles + 1)], float)
    pts_l = (Tc[:, None, :] + offs[None, :, :]).reshape(-1, 2)
    pts = pts_l @ B.T
    tri = Delaunay(pts)
    a = pts[tri.simplices[:, 0]]
    b = pts[tri.simplices[:, 1]]
    c = pts[tri.simplices[:, 2]]
    # circumcentre and circumradius
    d = 2 * (a[:, 0] * (b[:, 1] - c[:, 1]) + b[:, 0] * (c[:, 1] - a[:, 1])
             + c[:, 0] * (a[:, 1] - b[:, 1]))
    ok = np.abs(d) > 1e-14
    na, nb, nc = (a ** 2).sum(1), (b ** 2).sum(1), (c ** 2).sum(1)
    ux = (na * (b[:, 1] - c[:, 1]) + nb * (c[:, 1] - a[:, 1]) + nc * (a[:, 1] - b[:, 1]))
    uy = (na * (c[:, 0] - b[:, 0]) + nb * (a[:, 0] - c[:, 0]) + nc * (b[:, 0] - a[:, 0]))
    with np.errstate(invalid="ignore", divide="ignore"):
        cx, cy = ux / d, uy / d
    cen = np.stack([cx, cy], 1)
    # keep circumcentres lying in the central fundamental cell
    cl = np.linalg.solve(B, cen.T).T
    inside = ok & (cl[:, 0] >= -1e-9) & (cl[:, 0] < 1 + 1e-9) \
                & (cl[:, 1] >= -1e-9) & (cl[:, 1] < 1 + 1e-9)
    if not inside.any():
        return float("inf")
    r = np.linalg.norm(cen[inside] - a[inside], axis=1)
    return float(r.max())


def covering_radius_grid(T, b1, b2, K=200):
    """Independent rigorous UPPER bound (grid + 1-Lipschitz slack). Slow; for cross-checking."""
    B = np.array([b1, b2], float).T
    det = np.linalg.det(B)
    if abs(det) < 1e-14:
        return float("inf")
    Tc = np.linalg.solve(B, np.asarray(T, float).T).T
    g = np.stack(np.meshgrid(np.arange(K) / K, np.arange(K) / K, indexing="ij"), -1).reshape(-1, 2)
    d = g[:, None, :] - Tc[None, :, :]
    d -= np.floor(d + 0.5)
    best = None
    for oa in (-1, 0, 1):
        for ob in (-1, 0, 1):
            xy = (d + np.array([oa, ob])) @ B.T
            n2 = (xy ** 2).sum(-1)
            best = n2 if best is None else np.minimum(best, n2)
    slack = (np.linalg.norm(b1) + np.linalg.norm(b2)) / (2 * K)
    return math.sqrt(best.min(axis=1).max()) + slack


if __name__ == "__main__":
    print("validation of Delaunay covering radius against known lattices")
    cases = [
        ("Z^2",                [[0.0, 0.0]], (1, 0), (0, 1),          math.sqrt(2) / 2),
        ("1x3 rectangular",    [[0.0, 0.0]], (1, 0), (0, 3),          math.sqrt(10) / 2),
        ("hexagonal (covol 1)", [[0.0, 0.0]],
         (math.sqrt(2 / math.sqrt(3)), 0.0),
         (math.sqrt(2 / math.sqrt(3)) / 2, math.sqrt(2 / math.sqrt(3)) * math.sqrt(3) / 2),
         math.sqrt(2 / math.sqrt(3)) / math.sqrt(3)),
        ("D2 = Z^2 u (Z^2+(.5,.5))", [[0.0, 0.0], [0.5, 0.5]], (1, 0), (0, 1), 0.5),
    ]
    for name, T, b1, b2, want in cases:
        got = covering_radius(np.array(T), b1, b2)
        grid = covering_radius_grid(np.array(T), b1, b2, 300)
        flag = "OK" if abs(got - want) < 1e-9 else "MISMATCH"
        print(f"  {name:28s} delaunay={got:.9f} want={want:.9f} {flag:9s} gridUB={grid:.6f}")
