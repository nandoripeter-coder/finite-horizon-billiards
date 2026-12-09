"""Few-balls programme, approach D done properly: sequential LINEAR programming on hole vertices.

For a direction p the projected disks (centre q_k = E c_k + lattice, radius r_k) leave the plane
uncovered where f(x) = min_k |x - q_k| - r_k > 0.  Local maxima of f are vertices of the
additively weighted Voronoi diagram: points equidistant (in |x-q|-r) from three disks a,b,c, with
common value v.  v is a smooth function of the parameters there, with gradient by the implicit
function theorem:
      g_k(x, v) = |x - q_k| - r_k - v = 0 (k = a,b,c)  ->  dv = sum_k w_k ( -u_k . E dc_k - dr_k ),
      w = -(J^-T e_3),   J = [[u_a^T, -1], [u_b^T, -1], [u_c^T, -1]],   u_k = (x-q_k)/|x-q_k|.
Each iteration: find every vertex with v > -WINDOW in every direction of the working set, and
every ball pair within WINDOW of touching, then solve
      max s   s.t.  v_t + grad v_t . D <= -s              (every tracked vertex)
                    gap_ij + grad gap_ij . D >= GAP        (every near pair; gap = |dc| - r_i - r_j)
                    |D|_inf <= tau,  RMIN <= r + dr <= 1/2
and accept the step if the true merit (min over the worst vertex and the pair gaps) improves,
else shrink tau.  Feasible (all v < 0 with margin) -> rationalise -> exact fb_verify; failing
directions found by the verifier join the working set.

    python3 -u code/fb_slp.py delete --start results/fewballs/s19.json --which 16
"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))

import argparse
import itertools
import json
import math
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

from certify import Plane  # noqa: E402
from fb_verify import load, save, verify, check_disjoint  # noqa: E402

WINDOW = 0.02
BASIS = np.eye(3)  # lattice basis (columns): the torus is R^3 / BASIS Z^3; centres in lattice coords
RTIE = False     # equal radii: every radius move equals ball 0's
PTIES = None     # list of (i, j, P): centre move of j = P @ move of i, same radius move (i == j: fixed point)
TIES = None      # list of index groups whose members move identically (orbit copies)
OFF3 = np.array(list(itertools.product((-1, 0, 1), repeat=3)), float)
RMAXB = 0.57     # radius bound for the translate range: r <= lambda_1/2 <= 2^(1/6)/2 = 0.561 on a det-1 lattice

# C++ port of Dir.vertices (code/fb_vertices.cpp; build: g++ -O2 -march=native -ffp-contract=off -shared -fPIC -o code/fb_vertices.so
# code/fb_vertices.cpp).  Used when the library loads, unless FB_SLOW=1; checked by code/fb_vertices_check.py.
import ctypes, os  # noqa: E401,E402
_LIB = None
if not os.environ.get("FB_SLOW"):
    try:
        _LIB = ctypes.CDLL(ROOT + "/code/fb_vertices.so")
        _dp, _ip = np.ctypeslib.ndpointer(np.float64, flags="C"), np.ctypeslib.ndpointer(np.int32, flags="C")
        _LIB.fb_vertices.argtypes = [_dp, _dp, ctypes.c_int, _dp, ctypes.c_int, _dp, ctypes.c_double,
                                     ctypes.c_double, _dp, _dp, _ip, _ip, ctypes.c_int]
        _LIB.fb_vertices.restype = ctypes.c_int
    except OSError:
        _LIB = None


def primitive_dirs(maxnorm2):
    out = []
    N = int(math.isqrt(maxnorm2)) + 1
    for a in range(0, N + 1):
        for b in range(-N, N + 1):
            for c in range(-N, N + 1):
                if (a, b, c) == (0, 0, 0) or a * a + b * b + c * c > maxnorm2:
                    continue
                if a == 0 and (b < 0 or (b == 0 and c < 0)):
                    continue
                if math.gcd(math.gcd(a, abs(b)), abs(c)) != 1:
                    continue
                out.append((a, b, c))
    return sorted(out, key=lambda p: sum(x * x for x in p))


class Dir:
    def __init__(self, p, K=72):
        pl = Plane(p)
        self.p = tuple(p)
        pv = BASIS @ np.array(p, float)
        pv /= np.linalg.norm(pv)
        e1 = np.cross(pv, [1.0, 0, 0] if abs(pv[0]) < 0.9 else [0, 1.0, 0])
        e1 /= np.linalg.norm(e1)
        e2 = np.cross(pv, e1)
        self.E = np.stack([e1, e2]) @ BASIS                  # (2,3): lattice coords -> plane coords
        u, v = np.array(pl.u, float), np.array(pl.v, float)
        U, V = self.E @ u, self.E @ v                        # cartesian lattice basis
        # Gauss-reduce in the PLANE metric: Plane's basis is reduced for Z^3 only, and on a general
        # lattice it can be arbitrarily skewed (2026-10-22: |U| 3.2 on a cell of area 0.14 -> the old
        # fixed +-2 translates missed covering balls and reported a hole the brute force covers by 0.3).
        while True:
            if U @ U > V @ V:
                U, V = V, U
            ratio = float(U @ V / (U @ U))
            if abs(ratio) <= 0.5 + 1e-9:     # reduced. NOT round(ratio) == 0: at |ratio| = 1/2 + ulp (Z^3,
                break                         # p = (1,-5,-1)) that flips +-1/2 forever -- hung every run 2026-10-22
            V = V - round(ratio) * U
        self.U, self.V = U, V
        self.L = np.stack([self.U, self.V], 1)               # (2,2) columns
        self.Linv = np.linalg.inv(self.L)
        self.K = K
        g = (np.arange(K) + 0.5) / K
        A, B = np.meshgrid(g, g, indexing="ij")
        self.grid = np.stack([A.ravel(), B.ravel()], 1) @ self.L.T
        self.h = max(np.linalg.norm(self.U), np.linalg.norm(self.V)) / K
        # translates: every site that can be the nearest one for a point of the cell.  Each ball has a
        # representative in the cell, so the minimiser lies within diam + RMAXB of the point, i.e. within
        # 2 diam + RMAXB of the cell's corner.
        diam = max(np.linalg.norm(self.U + self.V), np.linalg.norm(self.U - self.V))
        R = 2 * diam + RMAXB
        area = abs(np.linalg.det(self.L))
        nj = int(math.ceil(R * np.linalg.norm(self.V) / area)) + 1     # R / height across V
        nk = int(math.ceil(R * np.linalg.norm(self.U) / area)) + 1
        self.T = np.array([(j, k) for j in range(-nj, nj + 1) for k in range(-nk, nk + 1)
                           if np.linalg.norm(j * self.U + k * self.V) <= R + diam], float) @ self.L.T

    def sites(self, C):
        X = C @ self.E.T                                      # (m,2)
        ab = X @ self.Linv.T
        X = (ab - np.floor(ab)) @ self.L.T
        S = X[:, None, :] + self.T[None, :, :]                # (m,25,2)
        return S

    def f(self, S, r, X):
        D = np.sqrt(((X[:, None, None, :] - S[None]) ** 2).sum(-1))   # (n,m,25)
        return (D - r[None, :, None]).reshape(len(X), -1)

    def vertices(self, C, r, window=WINDOW):
        if _LIB is None:
            return self.vertices_py(C, r, window)
        if not hasattr(self, "Ln"):
            self.Ln = np.ascontiguousarray(self.L / np.linalg.norm(self.L, axis=0))
            self.gridc = np.ascontiguousarray(self.grid)
        Sflat = np.ascontiguousarray(self.sites(C).reshape(-1, 2))
        nper = Sflat.shape[0] // len(r)
        rflat = np.ascontiguousarray(np.repeat(np.asarray(r, float), nper))
        cap = 200
        ov, ox = np.empty(cap), np.empty(2 * cap)
        on, ot = np.empty(cap, np.int32), np.empty(3 * cap, np.int32)
        k = _LIB.fb_vertices(Sflat, rflat, len(rflat), self.gridc, self.K, self.Ln, self.h, window,
                             ov, ox, on, ot, cap)
        return [(float(ov[i]), ox[2 * i:2 * i + 2].copy(),
                 [(int(ot[3 * i + t]) // nper, Sflat[ot[3 * i + t]]) for t in range(on[i])]) for i in range(k)]

    def vertices_py(self, C, r, window=WINDOW):
        """list of (v, x, trip) for local maxima of f with v > -window.  trip: 3 (k, site) for a
        true Voronoi vertex (smooth implicit gradient), or 1 (k, site) for a point constraint."""
        S = self.sites(C)
        K = self.K
        vals = self.f(S, r, self.grid)
        fmin = vals.min(1)
        Fg = fmin.reshape(K, K)
        # periodic 8-neighbour local maxima of the grid
        loc = np.ones((K, K), bool)
        for di in (-1, 0, 1):
            for dj in (-1, 0, 1):
                if di or dj:
                    loc &= Fg >= np.roll(np.roll(Fg, di, 0), dj, 1)
        cand = np.where(loc.ravel() & (fmin > -window - 1.5 * self.h))[0]
        out = []
        Sflat = S.reshape(-1, 2)
        rflat = np.repeat(r, S.shape[1])
        kflat = np.repeat(np.arange(len(r)), S.shape[1])
        taken = []
        g16 = (np.arange(16) + 0.5) / 16 - 0.5
        P16 = np.stack(np.meshgrid(g16, g16, indexing="ij"), -1).reshape(-1, 2)
        for g in cand[np.argsort(-fmin[cand])][:200]:
            x = self.grid[g].copy()
            span = 3.0 * self.h
            for _ in range(4):                               # zoom: 16x16 patch, 4 levels
                pts = x[None, :] + span * P16 @ (self.L / np.linalg.norm(self.L, axis=0)).T
                pv = (np.linalg.norm(pts[:, None, :] - Sflat[None], axis=2) - rflat[None]).min(1)
                x = pts[int(np.argmax(pv))]
                span /= 6
            d = np.linalg.norm(Sflat - x[None, :], axis=1) - rflat
            near = np.argsort(d)[:5]
            best = None
            for tri in itertools.combinations(near, 3):
                tri = np.array(tri)
                xn, v, ok = x.copy(), float(d[tri].mean()), False
                for _ in range(40):
                    diff = xn[None, :] - Sflat[tri]
                    n = np.linalg.norm(diff, axis=1)
                    if n.min() < 1e-12:
                        break
                    J = np.concatenate([diff / n[:, None], -np.ones((3, 1))], 1)
                    try:
                        step = np.linalg.solve(J, -(n - rflat[tri] - v))
                    except np.linalg.LinAlgError:
                        break
                    xn += step[:2]
                    v += step[2]
                    if np.abs(step).max() < 1e-13:
                        ok = True
                        break
                if not ok or np.linalg.norm(xn - x) > 3 * self.h:
                    continue
                dall = np.linalg.norm(Sflat - xn[None, :], axis=1) - rflat
                if dall.min() < v - 1e-10:
                    continue                                  # not a vertex of the diagram
                if best is None or v > best[0]:
                    best = (v, xn.copy(), tri)
            if best is not None and best[0] > -window:
                v, xn, tri = best
                if not any(np.linalg.norm(xn - t) < 1e-9 for t in taken):
                    taken.append(xn.copy())
                    out.append((v, xn, [(int(kflat[t]), Sflat[t]) for t in tri]))
                continue
            # fallback: the refined point itself, against its nearest disk (always valid)
            t = int(np.argmin(d))
            if d[t] > -window:
                out.append((float(d[t]), x, [(int(kflat[t]), Sflat[t])]))
        return out

    def grad(self, x, v, trip, r, m):
        """d v / d(C (m,3), r (m,)) at a vertex, flattened to length 4m"""
        diff = np.array([x - s for _, s in trip])
        n = np.linalg.norm(diff, axis=1)
        u = diff / n[:, None]
        if len(trip) == 1:                                   # point constraint, x fixed
            k = trip[0][0]
            gC = np.zeros((m, 3)); gR = np.zeros(m)
            gC[k] = -(u[0] @ self.E); gR[k] = -1.0
            return np.concatenate([gC.ravel(), gR])
        J = np.concatenate([u, -np.ones((3, 1))], 1)
        if abs(np.linalg.det(J)) < 1e-9:                     # degenerate vertex: point constraint
            return self.grad(x, v, trip[:1], r, m)
        w = -np.linalg.solve(J.T, np.array([0, 0, 1.0]))    # dv = sum_k w_k (dg_k/dtheta)
        # dg_k = -u_k . dq_k - dr_k ; dv = -sum w_k dg_k ... sign: J dz + dg_theta = 0,
        # dz = -J^-1 dg_theta, dv = e3.dz = -(J^-T e3) . dg_theta = w . dg_theta
        gC = np.zeros((m, 3))
        gR = np.zeros(m)
        for wk, uk, (k, _) in zip(w, u, trip):
            gC[k] += wk * (-(uk @ self.E))
            gR[k] += wk * (-1.0)
        return np.concatenate([gC.ravel(), gR])


def pair_gaps(C, r, window=WINDOW):
    """[(gap, i, j, unit vector c_i - c_j - n)] for pairs within window of touching"""
    out = []
    m = len(r)
    for i in range(m):
        for j in range(i, m):
            d = C[i] - C[j]
            d = d - np.round(d)
            for o in OFF3:
                if i == j and not o.any():
                    continue
                dd = BASIS @ (d + o)
                L = np.linalg.norm(dd)
                gap = L - r[i] - r[j]
                if gap < window:
                    out.append((gap, i, j, BASIS.T @ (dd / L)))   # gradient in lattice coords
    return out


def merit(dirs, C, r):
    worst = -1.0
    allv = {}
    for d in dirs:
        vs = d.vertices(C, r)
        allv[d.p] = vs
        if vs:
            worst = max(worst, max(v for v, _, _ in vs))
    pg = pair_gaps(C, r)
    mingap = min([g for g, *_ in pg], default=1.0)
    return worst, mingap, allv, pg


def slp(C, r, dirs, iters=300, tau=0.01, GAP=2e-5, target=3e-4, RMIN=0.004, log=print,
        frozen=None):
    C, r = C.copy() % 1, r.copy()
    m = len(r)
    worst, mingap, allv, pg = merit(dirs, C, r)
    score = max(worst, GAP - mingap)
    for it in range(iters):
        if worst < -target and mingap > GAP / 2:
            return C, r, worst, True
        A, b = [], []
        nv = 0
        for d in dirs:
            for v, x, trip in allv[d.p]:
                g = d.grad(x, v, trip, r, m)
                A.append(np.concatenate([g, [1.0]]))
                b.append(-v)
                nv += 1
        for gap, i, j, u in pg:
            row = np.zeros(4 * m + 1)
            if i != j:
                row[3 * i:3 * i + 3] -= u
                row[3 * j:3 * j + 3] += u
            row[3 * m + i] += 1
            row[3 * m + j] += 1
            A.append(row)
            b.append(gap - GAP)                      # -(dgap) <= gap - GAP
        cost = np.zeros(4 * m + 1)
        cost[-1] = -1.0
        bnds = [(-tau, tau)] * (3 * m) + [(max(-tau, RMIN - rk), min(tau, 0.5 - rk)) for rk in r] \
            + [(None, None)]
        if frozen is not None:
            for k in np.where(frozen)[0]:
                for t in range(3):
                    bnds[3 * k + t] = (0, 0)
                bnds[3 * m + k] = (0, 0)
        if not A:
            return C, r, worst, True
        Aeq = None
        if TIES:
            rows = []
            for g in TIES:
                for k in g[1:]:
                    for t in range(3):
                        row = np.zeros(4 * m + 1); row[3 * g[0] + t] = 1; row[3 * k + t] = -1; rows.append(row)
                    row = np.zeros(4 * m + 1); row[3 * m + g[0]] = 1; row[3 * m + k] = -1; rows.append(row)
            Aeq = np.array(rows)
        if RTIE:
            rows = [] if Aeq is None else list(Aeq)
            for k in range(1, m):
                row = np.zeros(4 * m + 1); row[3 * m] = 1; row[3 * m + k] = -1; rows.append(row)
            Aeq = np.array(rows)
        if PTIES:
            rows = [] if Aeq is None else list(Aeq)
            for i, j, P in PTIES:
                for t in range(3):
                    row = np.zeros(4 * m + 1)
                    row[3 * j + t] += 1
                    row[3 * i:3 * i + 3] -= P[t]
                    rows.append(row)
                if i != j:
                    row = np.zeros(4 * m + 1); row[3 * m + j] = 1; row[3 * m + i] = -1; rows.append(row)
            Aeq = np.array(rows)
        res = linprog(cost, A_ub=np.array(A), b_ub=np.array(b), bounds=bnds, method="highs",
                      A_eq=Aeq, b_eq=None if Aeq is None else np.zeros(len(Aeq)))
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        D = res.x
        if False: log(f"      LP predicts s = {D[-1]:+.3e} at tau {tau:.1e}")
        C2 = (C + D[:3 * m].reshape(m, 3)) % 1
        r2 = r + D[3 * m:4 * m]
        w2, g2, allv2, pg2 = merit(dirs, C2, r2)
        s2 = max(w2, GAP - g2)
        if s2 < score:
            C, r, worst, mingap, allv, pg, score = C2, r2, w2, g2, allv2, pg2, s2
            tau = min(tau * 1.5, 0.05)
        else:
            tau /= 2
            if tau < 1e-7:
                break
        if log and it % 10 == 0:
            log(f"      it {it}: worst v {worst:+.3e}  min gap {mingap:+.2e}  tau {tau:.1e}  "
                f"vertices {nv}  pairs {len(pg)}")
    return C, r, worst, worst < -target / 3 and mingap > 0


def shrink(C, r, dirs, k, iters=400, tau=0.005, GAP=2e-5, margin=2e-4, RMIN=0.004, log=print):
    """Continuation: minimise r_k keeping every tracked hole covered at `margin` and all pair gaps
    >= GAP.  Returns (C, r, success) where success means r_k reached RMIN with coverage kept."""
    C, r = C.copy() % 1, r.copy()
    m = len(r)
    worst, mingap, allv, pg = merit(dirs, C, r)
    if worst > -margin / 3:
        return C, r, False
    for it in range(iters):
        if r[k] <= RMIN * 1.01:
            return C, r, True
        A, b = [], []
        for d in dirs:
            for v, x, trip in allv[d.p]:
                g = d.grad(x, v, trip, r, m)
                A.append(g)
                b.append(-margin - v)
        for gap, i, j, u in pg:
            row = np.zeros(4 * m)
            if i != j:
                row[3 * i:3 * i + 3] -= u
                row[3 * j:3 * j + 3] += u
            row[3 * m + i] += 1
            row[3 * m + j] += 1
            A.append(row)
            b.append(gap - GAP)
        cost = np.zeros(4 * m)
        cost[3 * m + k] = 1.0
        bnds = [(-tau, tau)] * (3 * m) + [(max(-tau, RMIN - rk), min(tau, 0.5 - rk)) for rk in r]
        res = linprog(cost, A_ub=np.array(A), b_ub=np.array(b), bounds=bnds, method="highs")
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        D = res.x
        C2 = (C + D[:3 * m].reshape(m, 3)) % 1
        r2 = r + D[3 * m:]
        w2, g2, allv2, pg2 = merit(dirs, C2, r2)
        if w2 < -margin / 3 and g2 > GAP / 2 and r2[k] < r[k] - 1e-9:
            C, r, worst, mingap, allv, pg = C2, r2, w2, g2, allv2, pg2
            tau = min(tau * 1.5, 0.03)
        else:
            tau /= 2
            if tau < 1e-7:
                break
        if log and it % 20 == 0:
            log(f"      shrink it {it}: r_k {r[k]:.4f}  worst {worst:+.2e}  tau {tau:.1e}")
    return C, r, False


def insert_at_hole(C, r, dirs, rng=None, pick=0):
    """Add one ball at the (pick-th) deepest hole: best-clearance point on its 3-D line."""
    holes = []
    for d in dirs:
        for v, x, _ in d.vertices(C, r, window=1.0):
            holes.append((v, x, d))
    holes.sort(key=lambda t: -t[0])
    v, x, d = holes[min(pick, len(holes) - 1)]
    pv = np.array(d.p, float)
    L = np.linalg.norm(pv)
    X0 = d.E.T @ x
    ts = np.linspace(0, L, 600, endpoint=False)
    pts = X0[None, :] + ts[:, None] * (pv / L)[None, :]
    clear = np.full(len(pts), np.inf)
    for k in range(len(r)):
        Dd = pts[:, None, :] - C[k][None, None, :] - OFF3[None, :, :]
        Dd -= np.round(Dd)
        clear = np.minimum(clear, np.sqrt((Dd ** 2).sum(-1)).min(1) - r[k])
    t = int(np.argmax(clear))
    rnew = float(min(0.95 * clear[t], 0.45))
    return np.vstack([C, pts[t] % 1]), np.append(r, max(rnew, 0.01)), (v, d.p, rnew)


def insert_setcover(C, r, dirs, nt=300, rcap=0.45):
    """Add one ball where it closes the most (weighted) holes, over ALL directions at once.

    Candidates: points along the 3-D lines over every open hole (v > 0).  A candidate at clearance
    c gets radius 0.95c; it closes hole h of direction d if |proj_d(pt) - x_h| (mod the projected
    lattice) + v_h < radius, i.e. the new disk contains the hole's deepest point with room v_h.
    Score = sum of v_h over closed holes (ties to larger radius).  The greedy deepest-hole rule
    closes one symmetric copy at a time; this closes e.g. one hole per axis at a tetrahedral site.
    """
    holes = []
    for d in dirs:
        for v, x, _ in d.vertices(C, r, window=1.0):
            if v > 0:
                holes.append((v, x, d))
    if not holes:
        return None
    cand = []
    for v, x, d in holes:
        pv = np.array(d.p, float)
        L = np.linalg.norm(pv)
        ts = np.linspace(0, L, nt, endpoint=False)
        cand.append((d.E.T @ x)[None, :] + ts[:, None] * (pv / L)[None, :])
    P = np.concatenate(cand) % 1
    clear = np.full(len(P), np.inf)
    for k in range(len(r)):
        Dd = P[:, None, :] - C[k][None, None, :] - OFF3[None, :, :]
        Dd -= np.round(Dd)
        clear = np.minimum(clear, np.sqrt((Dd ** 2).sum(-1)).min(1) - r[k])
    rad = np.minimum(0.95 * clear, rcap)
    score = np.zeros(len(P))
    for v, x, d in holes:
        X = P @ d.E.T                                        # projected candidates
        ab = (X - x[None, :]) @ d.Linv.T
        ab -= np.round(ab)
        dist = np.full(len(P), np.inf)
        for oa in (-1, 0, 1):                                 # the basis may be skew: 3x3 translates
            for ob in (-1, 0, 1):
                dist = np.minimum(dist, np.linalg.norm((ab + [oa, ob]) @ d.L.T, axis=1))
        score += np.where(dist + v < rad, v, 0.0)
    score = score + 1e-6 * rad
    t = int(np.argmax(score))
    return (np.vstack([C, P[t]]), np.append(r, max(float(rad[t]), 0.01)),
            (float(score[t]), int((score > 0).sum()), float(rad[t])))


def rationalise(C, r, den=100000, rden=1000000):
    Cq = [tuple(F(int(round(x * den)) % den, den) for x in c) for c in C]
    Rq = [F(max(1, int(math.floor(float(x) * rden))), rden) for x in r]
    for _ in range(500):
        ok, info = check_disjoint(Cq, Rq)
        if ok:
            return Cq, Rq
        i, j = info[0], info[1]
        Rq[i] -= F(1, rden)
        Rq[j] -= F(1, rden)
    return None


def attempt(C, r, dirs, tag, log=print, rounds=8, frozen=None, target=3e-4, GAP=2e-5, den=100000, rden=1000000):
    """SLP, then exact verification; failing directions join the working set."""
    for rnd in range(rounds):
        C, r, worst, ok = slp(C, r, dirs, log=log, frozen=frozen, target=target, GAP=GAP)
        log(f"    round {rnd}: SLP worst v {worst:+.3e} ok={ok} ({len(dirs)} dirs)")
        if not ok:
            return None, dirs
        q = rationalise(C, r, den=den, rden=rden)
        if q is None:
            log("    rationalise failed")
            return None, dirs
        res = verify(*q, verbose=False, stop_at_first=False)
        log(f"    exact: pass={res['pass']} fails={res.get('fails')} reason={res.get('reason')}")
        if res["pass"]:
            # prune balls the optimiser shrank to the floor, if the table survives without them
            Cq, Rq = q
            keep = [i for i in range(len(Rq)) if Rq[i] > F(1, 100)]
            if len(keep) < len(Rq):
                res2 = verify([Cq[i] for i in keep], [Rq[i] for i in keep], verbose=False)
                log(f"    prune {len(Rq)} -> {len(keep)}: pass={res2['pass']}")
                if res2["pass"]:
                    q, res, r = ([Cq[i] for i in keep], [Rq[i] for i in keep]), res2, r[keep]
            out = f"results/fewballs/slp-{tag}-to{len(q[1])}.json"
            save(out, *q, name=f"fb_slp {tag}", extra={"verify": res})
            return out, dirs
        known = {d.p for d in dirs}
        new = [tuple(p) for p in res.get("fails", []) if tuple(p) not in known]
        if not new:
            log("    exact verifier fails on a working-set direction (margin lost in rounding?)")
            return None, dirs
        dirs = dirs + [Dir(p) for p in new[:20]]
    return None, dirs


def to_float(Cq, Rq):
    return np.array([[float(x) for x in c] for c in Cq]), np.array([float(x) for x in Rq])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["delete", "polish", "random", "swap", "shrink", "grow", "merge", "orbitdel", "sym"])
    ap.add_argument("--m", type=int, default=7)
    ap.add_argument("--starts", type=int, default=1000)
    ap.add_argument("--start", default="results/fewballs/s19.json")
    ap.add_argument("--which", default="all")
    ap.add_argument("--maxn2", type=int, default=6)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--jitter", type=float, default=0.0)
    ap.add_argument("--chain", action="store_true")
    ap.add_argument("--tag", default="slp")
    ap.add_argument("--target", type=float, default=3e-4)
    ap.add_argument("--gap", type=float, default=2e-5)
    ap.add_argument("--den", type=int, default=100000)
    ap.add_argument("--rden", type=int, default=1000000)
    ap.add_argument("--na", type=int, default=2, help="sym: number of 3-orbits")
    ap.add_argument("--nb", type=int, default=1, help="sym: number of diagonal balls")
    ap.add_argument("--orbit", default="fcc", choices=["fcc", "bcc", "c2"])
    ap.add_argument("--restarts", type=int, default=1)
    ap.add_argument("--freeze", type=int, default=0, help="keep the first k balls fixed (FCC for Lean)")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    t0 = time.time()
    if args.mode == "sym":
        # tables invariant under P: (x,y,z) -> (z,x,y): nb balls on the diagonal + na orbits of 3
        P = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], float)      # P @ (x,y,z) = (z,x,y)
        dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        m = args.nb + 3 * args.na
        for st in range(args.starts):
            C, r, PT = [], [], []
            for k in range(args.nb):
                sd = rng.random()
                C.append([sd, sd, sd]); r.append(rng.uniform(0.15, 0.48)); PT.append((len(C) - 1, len(C) - 1, P))
            for k in range(args.na):
                x = rng.random(3); rk = rng.uniform(0.08, 0.3)
                i0 = len(C)
                C.append(list(x)); r.append(rk)
                C.append(list(P @ x)); r.append(rk); PT.append((i0, i0 + 1, P))
                C.append(list(P @ P @ x)); r.append(rk); PT.append((i0 + 1, i0 + 2, P))
            C, r = np.array(C) % 1, np.array(r)
            for _ in range(300):                      # symmetric shrink keeps radii tied
                pg = pair_gaps(C, r, window=2e-5)
                if not pg:
                    break
                r *= 0.97
            PTIES = PT
            C2, r2, worst, ok = slp(C, r, dirs, log=None)
            out = None
            if ok:
                out, _ = attempt(C2, r2, list(dirs), f"{args.tag}-b{args.nb}a{args.na}-s{args.seed}-{st}", log=lambda *a: None)
            print(f"[{time.time()-t0:.0f}s] start {st}: m={m} (nb={args.nb}, na={args.na}) worst {worst:+.4e} -> {out}", flush=True)
            if out:
                print(f"SUCCESS m={m}: {out}", flush=True)
        sys.exit(0)
    if args.mode == "orbitdel":
        # delete-repair on an FCC-periodic table: balls grouped into orbits, orbits tied in the LP
        SH = np.array({"fcc": [[0, 0, 0], [.5, .5, 0], [.5, 0, .5], [0, .5, .5]],
                       "bcc": [[0, 0, 0], [.5, .5, .5]], "c2": [[0, 0, 0], [.5, .5, 0]]}[args.orbit])
        cur = args.start
        while True:
            cfg, Cq, Rq = load(cur)
            C0, r0 = to_float(Cq, Rq)
            groups, seen = [], set()
            for i in range(len(r0)):
                if i in seen:
                    continue
                g = [i]
                for sh in SH[1:]:
                    tgt = (C0[i] + sh) % 1
                    j = [k for k in range(len(r0)) if k not in seen and k != i and k not in g
                         and np.abs(((C0[k] - tgt + 0.5) % 1) - 0.5).max() < 1e-7]
                    assert j, "table is not FCC-periodic"
                    g.append(j[0])
                seen.update(g)
                groups.append(g)
            mo = len(groups)
            print(f"[{time.time()-t0:.0f}s] {cur}: {len(r0)} balls = {mo} {args.orbit} orbits", flush=True)
            dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
            order = list(range(mo))
            rng.shuffle(order)
            nxt = None
            for o in [o for o in order for _ in range(args.restarts)]:
                keep = [k for q, g in enumerate(groups) if q != o for k in g]
                idx = {k: t for t, k in enumerate(keep)}
                TIES = [[idx[k] for k in g] for q, g in enumerate(groups) if q != o]
                C1, r1 = C0.copy(), r0.copy()
                if args.jitter > 0:                      # same random move for every copy of an orbit
                    for g in groups:
                        C1[g] = (C1[g] + rng.normal(0, args.jitter, 3)) % 1
                    for _ in range(200):
                        pg = pair_gaps(C1, r1, window=2e-5)
                        if not pg:
                            break
                        for gap, i, j, _u in pg:
                            for q in (i, j):
                                gq = next(g for g in groups if q in g)
                                r1[gq] = np.maximum(0.005, r1[gq] + min(gap, 0) / 2 - 1e-5)
                print(f"    delete orbit {o} (r={r0[groups[o][0]]:.4f}) -> {mo-1} orbits", flush=True)
                out, _ = attempt(C1[keep], r1[keep], list(dirs), f"{args.tag}-o{mo-1}", log=lambda *a: None)
                if out:
                    print(f"SUCCESS {mo-1} {args.orbit} orbits: {out}", flush=True)
                    nxt = out
                    break
            if not nxt:
                break
            cur = nxt
        sys.exit(0)
    if args.mode == "merge":
        cfg, Cq, Rq = load(args.start)
        C0, r0 = to_float(Cq, Rq)
        m = len(r0)
        dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        rng.shuffle(pairs)
        for (i, j) in pairs:
            keep = [k for k in range(m) if k not in (i, j)]
            for how in ("mid", "setcover"):
                C, r = C0[keep].copy(), r0[keep].copy()
                if how == "mid":
                    dlt = C0[j] - C0[i]
                    dlt -= np.round(dlt)
                    w = r0[j] / (r0[i] + r0[j])
                    X = (C0[i] + w * dlt) % 1
                    cl = np.inf
                    for k in range(len(r)):
                        Dd = X - C[k] - OFF3
                        Dd -= np.round(Dd)
                        cl = min(cl, np.sqrt((Dd ** 2).sum(-1)).min() - r[k])
                    C, r = np.vstack([C, X]), np.append(r, max(min(0.95 * cl, 0.45), 0.01))
                else:
                    got = insert_setcover(C, r, dirs)
                    if got is None:
                        continue
                    C, r, _ = got
                print(f"[{time.time()-t0:.0f}s] m={m}: merge {i},{j} ({how}) new r={r[-1]:.4f}", flush=True)
                out, _ = attempt(C, r, list(dirs), f"{args.tag}-mg{i}_{j}{how}", log=lambda *a: None)
                if out:
                    print(f"SUCCESS m={m-1}: {out}", flush=True)
                    sys.exit(0)
        sys.exit(0)
    if args.mode == "grow":
        cfg, Cq, Rq = load(args.start)
        C, r = to_float(Cq, Rq)
        dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        for step in range(args.m):
            C, r, worst, ok = slp(C, r, dirs, log=None, iters=200)
            print(f"[{time.time()-t0:.0f}s] m={len(r)}: SLP worst {worst:+.3e} ok={ok}", flush=True)
            if ok:
                out, dirs = attempt(C, r, dirs, f"{args.tag}", log=lambda *a: None)
                if out:
                    print(f"SUCCESS m={len(r)}: {out}", flush=True)
                    break
            got = insert_setcover(C, r, dirs)
            if got is None:
                C, r, info = insert_at_hole(C, r, dirs)
                print(f"    insert at hole v={info[0]:+.4f} dir {info[1]} r={info[2]:.4f}", flush=True)
            else:
                C, r, info = got
                print(f"    set-cover insert: score {info[0]:.4f}, r={info[2]:.4f}", flush=True)
        sys.exit(0)
    if args.mode == "shrink":
        cfg, Cq, Rq = load(args.start)
        C0, r0 = to_float(Cq, Rq)
        m = len(r0)
        dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        order = list(np.argsort(r0))                       # smallest first
        for k in order:
            print(f"[{time.time()-t0:.0f}s] m={m}: shrink ball {k} (r={r0[k]:.4f})", flush=True)
            C, r, ok = shrink(C0, r0, dirs, int(k), log=print)
            print(f"    reached r_k = {r[k]:.4f}  ok={ok}", flush=True)
            if ok:
                keep = [i for i in range(m) if i != k]
                out, _ = attempt(C[keep], r[keep], list(dirs), f"{args.tag}-shr{k}")
                if out:
                    print(f"SUCCESS m={m-1}: {out}", flush=True)
                    break
        sys.exit(0)
    if args.mode == "swap":
        cfg, Cq, Rq = load(args.start)
        C0, r0 = to_float(Cq, Rq)
        m = len(r0)
        base_dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        rng.shuffle(pairs)
        for (i, j) in pairs:
            keep = [k for k in range(m) if k not in (i, j)]
            C, r = C0[keep].copy(), r0[keep].copy()
            # deepest hole over the working directions, lifted to the best point on its line
            best = None
            for d in base_dirs:
                for v, x, _ in d.vertices(C, r):
                    if best is None or v > best[0]:
                        best = (v, x, d)
            v, x, d = best
            pv = np.array(d.p, float)
            L = np.linalg.norm(pv)
            X0 = d.E.T @ x
            ts = np.linspace(0, L, 400, endpoint=False)
            pts = X0[None, :] + ts[:, None] * (pv / L)[None, :]
            clear = np.full(len(pts), np.inf)
            for k in range(len(r)):
                Dd = pts[:, None, :] - C[k][None, None, :] - OFF3[None, :, :]
                Dd -= np.round(Dd)
                clear = np.minimum(clear, np.sqrt((Dd ** 2).sum(-1)).min(1) - r[k])
            t = int(np.argmax(clear))
            rnew = min(0.95 * clear[t], 0.45)
            C = np.vstack([C, pts[t] % 1])
            r = np.append(r, max(rnew, 0.01))
            print(f"[{time.time()-t0:.0f}s] m={m}: swap out {i},{j} (r={r0[i]:.3f},{r0[j]:.3f}); "
                  f"hole v={v:+.4f} in {d.p}; insert r={rnew:.4f}", flush=True)
            out, _ = attempt(C, r, list(base_dirs), f"{args.tag}-sw{i}_{j}", log=lambda *a: None)
            if out:
                print(f"SUCCESS m={m-1}: {out}", flush=True)
                break
        sys.exit(0)
    if args.mode == "random":
        base_dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        for st in range(args.starts):
            C = rng.random((args.m, 3))
            r = rng.uniform(0.05, 0.25, args.m)
            # shrink until disjoint
            for _ in range(60):
                pg = pair_gaps(C, r, window=0.0)
                if not pg:
                    break
                r *= 0.9
            print(f"[{time.time()-t0:.0f}s] start {st}: m={args.m}", flush=True)
            out, _ = attempt(C, r, list(base_dirs), f"{args.tag}-s{args.seed}-{st}", log=lambda *a: None)
            if out:
                print(f"SUCCESS m={args.m}: {out}", flush=True)
        sys.exit(0)
    while True:
        cfg, Cq, Rq = load(args.start)
        C, r = to_float(Cq, Rq)
        m = len(r)
        base_dirs = [Dir(p) for p in primitive_dirs(args.maxn2)]
        if args.mode == "polish":
            out, _ = attempt(C, r, base_dirs, args.tag, target=args.target, GAP=args.gap,
                             den=args.den, rden=args.rden)
            print(out)
            break
        which = list(range(args.freeze, m)) if args.which == "all" else [int(x) for x in args.which.split(",")]
        rng.shuffle(which)
        success = None
        for k in [k for k in which for _ in range(args.restarts)]:
            keep = [i for i in range(m) if i != k]
            C1 = C[keep] + rng.normal(0, args.jitter, (m - 1, 3))
            C1[:args.freeze] = C[:args.freeze]
            fz = np.arange(m - 1) < args.freeze
            r1 = r[keep].copy()
            for _ in range(200):                     # jitter can create overlaps: shrink offenders
                pg = pair_gaps(C1, r1, window=2e-5)
                if not pg:
                    break
                for gap, i, j, _u in pg:
                    r1[i] = max(0.005, r1[i] + min(gap, 0) / 2 - 1e-5)
                    r1[j] = max(0.005, r1[j] + min(gap, 0) / 2 - 1e-5)
            print(f"[{time.time()-t0:.0f}s] m={m}: delete ball {k} ({[str(x) for x in Cq[k]]}, r={float(Rq[k]):.4f})",
                  flush=True)
            out, _ = attempt(C1, r1, list(base_dirs), f"{args.tag}-m{m-1}-d{k}", frozen=fz)
            if out:
                print(f"SUCCESS m={m-1}: {out}", flush=True)
                success = out
                break
        if not success or not args.chain:
            print(f"[{time.time()-t0:.0f}s] done; success={success}")
            break
        args.start = success
