"""Exact covering certificate for one rational direction p in d=4 (queue item 4, first version).

Claim certified: every line of direction p meets an open ball of the configuration, i.e. the projected
cell of pi_p(Z^4) is covered by the projected discs.

Data must be rational: centres k/DEN, radii m/RDEN (asserted). The projected lattice is described by an
integer 4x3 matrix W with [p | W] unimodular, reduced (via LLL on the projections) by an integer transform,
so that a point of the cell is y(s) = pi_p(W s), s in [0,1)^3, and the images of ball i are
pi_p(c_i + W m), m in Z^3.

Octree over s in [0,1)^3 with dyadic boxes. Float geometry only PROPOSES a ball (i, m) for a box; the box is
accepted as a leaf only if all 8 corners s satisfy, in Python integers,
      |p|^2 |V|^2 - (V.p)^2  <  |p|^2 (m_i)^2 L^2 / RDEN^2 * ...   (scaled, see covered_exact)
with V = L (W s - c_i - W m), L = DEN * 2^depth. The squared distance to the line is convex in s, so eight
strict corner inequalities imply the whole box lies inside the open ball. Nothing else is trusted.

usage: certify4d.py <config.npz | s1holes> <p e.g. 1,2,3,4> [max depth=14] [radius scale, e.g. 0.8]
"""
import os
import itertools
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.spatial import cKDTree
import d4lib as L

DEN, RDEN = int(os.environ.get("DEN", "96")), int(os.environ.get("RDEN", "10000"))  # env overrides; defaults unchanged
CHILD = list(itertools.product((0, 1), repeat=3))


def load(src, scale):
    if not isinstance(src, str):                         # (C, rad) arrays, e.g. a trial subset in a prune
        C, rad = src
    elif src == "s1holes":
        C, rad = L.s1_holes()
    else:
        z = np.load(src)
        C, rad = z["C"], z["rad"]
    rad = rad * scale
    ci = np.rint(C * DEN)
    assert np.abs(C * DEN - ci).max() < 1e-6, "centres not on 1/DEN"
    mi = np.floor(rad * RDEN + 1e-9)                  # round radii DOWN: never certify with a larger ball
    assert np.abs(rad * RDEN - mi).max() < 1e-6 or scale != 1.0, "radii not on 1/RDEN"
    return C, rad, ci.astype(np.int64), mi.astype(np.int64)     # no "% DEN": must match the float centres used to propose


def reduced_basis(p):
    U = L.unimodular_completion([p])
    W = U[:, 1:].astype(np.int64)
    Q = L.perp_basis([p])
    Bw = Q.T @ W.astype(float)
    Bred = L.lll(Bw)
    T = np.rint(np.linalg.solve(Bw, Bred)).astype(np.int64)
    assert abs(round(np.linalg.det(T.astype(float)))) == 1
    W2 = W @ T
    return W2, Q, Q.T @ W2.astype(float)


def certify(src, p, maxdepth=14, scale=1.0, record=False, score=None, k=3):
    """score (per ball, optional): among the k float proposals, try higher-score balls first (steers which balls the
    certificate uses; soundness unaffected, every leaf is still checked exactly). record=True also returns 'leaves' {(depth, lo): (ball index, lift m)} and the basis 'W' (4x3)."""
    t0 = time.time()
    rec = {}
    C, rad, ci, mi = load(src, scale)
    p = tuple(int(v) for v in p)
    pv = [int(v) for v in p]
    p2 = sum(v * v for v in pv)
    W, Q, B = reduced_basis(p)
    Wl = [[int(W[r, c]) for c in range(3)] for r in range(4)]
    Binv = np.linalg.inv(B)
    # ball images in s-coordinates: s_c + m, m in {-2..2}^3
    sc = (C @ Q) @ Binv.T
    base = np.floor(sc)
    ms = np.array(list(itertools.product(range(-2, 3), repeat=3)))
    Ps = (sc - base)[:, None, :] + ms[None]                       # s-coords of images
    mfull = (-base[:, None, :] + ms[None]).astype(np.int64)        # lift m so that image = c_i + W m ... (s = sc + m)
    Py = (Ps.reshape(-1, 3)) @ B.T
    owner = np.repeat(np.arange(len(C)), len(ms))
    mlift = mfull.reshape(-1, 3)
    radl = rad[owner]
    classes = [(r, np.nonzero(radl == r)[0]) for r in np.unique(radl)]
    trees = [(r, idx, cKDTree(Py[idx])) for r, idx in classes]

    def propose(centres, k=3):
        """float proposals: for each centre, the k (image) candidates with smallest dist - r across classes"""
        best_d = np.full((len(centres), k), np.inf)
        best_i = np.full((len(centres), k), -1)
        for r, idx, t in trees:
            kk = min(k, len(idx))
            d, j = t.query(centres, k=kk)
            if kk == 1:
                d, j = d[:, None], j[:, None]
            d = d - r
            allD = np.hstack([best_d, d])
            allI = np.hstack([best_i, idx[j]])
            order = np.argsort(allD, axis=1)[:, :k]
            best_d = np.take_along_axis(allD, order, 1)
            best_i = np.take_along_axis(allI, order, 1)
        return best_d, best_i

    def covered_exact(lo, depth, img):
        """all 8 corners of box lo/2^depth + [0, 1/2^depth]^3 strictly inside open ball image img"""
        i = int(owner[img])
        m = [int(v) for v in mlift[img]]
        # centre of the image in R^4 is c_i + W m, exactly (ci/DEN + W m)
        Lsc = DEN << depth                                           # common denominator for corners and centres
        cen = [int(ci[i, r]) * (1 << depth) + Lsc * sum(Wl[r][c] * m[c] for c in range(3)) for r in range(4)]
        bound = p2 * int(mi[i]) ** 2 * Lsc * Lsc                     # compare against RDEN^2 * (...)
        for dx in CHILD:
            s = [int(lo[c]) + dx[c] for c in range(3)]               # corner = s / 2^depth
            V = [DEN * sum(Wl[r][c] * s[c] for c in range(3)) - cen[r] for r in range(4)]
            vv = sum(v * v for v in V)
            vp = sum(V[r] * pv[r] for r in range(4))
            if RDEN * RDEN * (p2 * vv - vp * vp) >= bound:
                return False
        return True

    # Depth-first over CHUNKs of same-depth boxes (int64 arrays): memory ~ maxdepth * 8 * CHUNK boxes, whatever the
    # budget. (Breadth-first with a Python list per level was OOM-killed at 7 GB, BOXES=3e7, 2026-09-30.)
    # The budget counts visited boxes. worst_gap = max float (dist - r) of the best proposal over refined boxes:
    # > 0 means a box centre lies outside every ball, i.e. very likely a real hole rather than a tight fit.
    CHUNK = int(os.environ.get("CHUNK", 200000))
    budget = float(os.environ.get("BOXES", 3e6))
    open_abort = os.environ.get("OPEN_ABORT", "0") == "1"
    # OPEN_COLLECT=1: record every float-open box (centre outside every ball) without splitting it and go on; the
    # result is then never ok, and lists up to OPEN_MAX such boxes in "opens" (used by d4_holefill.py)
    collect = os.environ.get("OPEN_COLLECT", "0") == "1"
    open_max = int(float(os.environ.get("OPEN_MAX", "20000")))
    opens = []
    seen = set()          # collect mode: one recorded box per coarse cell (depth <= CDEPTH) -- adjacent tiny boxes of
    CDEPTH = 10           # one sliver / tangency otherwise filled OPEN_MAX (3e5 boxes -> 1 ball, 2026-10-01)

    def add_open(depth, v):
        key = (min(depth, CDEPTH),) + tuple(int(x) >> max(0, depth - CDEPTH) for x in v)
        if key not in seen:
            seen.add(key)
            opens.append((depth, tuple(int(x) for x in v)))
    stack = [(0, np.zeros((1, 3), dtype=np.int64))]
    kids = np.array(CHILD, dtype=np.int64)
    leaves, visited, maxd = 0, 0, 0
    worst = (-np.inf, None)
    while stack:
        depth, lo = stack.pop()
        if len(lo) > CHUNK:
            stack.append((depth, lo[CHUNK:]))
            lo = lo[:CHUNK]
        if depth > maxdepth and collect:            # collect mode: a too-deep box is a hole to fill; keep going
            for v in lo:
                add_open(depth, v)
            if len(opens) >= open_max:
                return dict(p=p, ok=False, reason="open (float), OPEN_MAX reached", leaves=leaves,
                            visited=visited, worst_gap=worst, opens=opens, secs=time.time() - t0)
            continue
        if depth > maxdepth:
            return dict(p=p, ok=False, reason=f"depth {maxdepth} exceeded", leaves=leaves, visited=visited,
                        worst_gap=worst, secs=time.time() - t0)
        maxd = max(maxd, depth)
        h = 1.0 / (1 << depth)
        centres = (lo + 0.5) * h @ B.T
        bd, bi = propose(centres, k)
        split = np.zeros(len(lo), dtype=bool)
        for n in range(len(lo)):
            visited += 1
            ok = False
            cand = range(bi.shape[1]) if score is None else \
                sorted(range(bi.shape[1]), key=lambda j: -score[owner[bi[n, j]]] if bi[n, j] >= 0 else np.inf)
            for kk in cand:
                if bi[n, kk] >= 0 and covered_exact(lo[n], depth, bi[n, kk]):
                    ok = True
                    break
            if ok:
                leaves += 1
                if record:
                    img = bi[n, kk]
                    rec[(depth, tuple(int(v) for v in lo[n]))] = (int(owner[img]), tuple(int(v) for v in mlift[img]))
            else:
                split[n] = True
                if bd[n, 0] > worst[0]:
                    worst = (float(bd[n, 0]), (depth, tuple(int(v) for v in lo[n])))
                if collect and bd[n, 0] > 0:
                    split[n] = False
                    add_open(depth, lo[n])
                    if len(opens) >= open_max:
                        return dict(p=p, ok=False, reason="open (float), OPEN_MAX reached", leaves=leaves,
                                    visited=visited, worst_gap=worst, opens=opens, secs=time.time() - t0)
                    continue
                if open_abort and bd[n, 0] > 0:     # a box centre outside every ball: give up (a failure is always safe)
                    return dict(p=p, ok=False, reason="open (float)", leaves=leaves, visited=visited,
                                worst_gap=worst, secs=time.time() - t0)
        if split.any():
            stack.append((depth + 1, (2 * lo[split][:, None, :] + kids[None]).reshape(-1, 3)))
        if visited > budget:
            return dict(p=p, ok=False, reason=f"box budget exceeded (max depth reached {maxd})", leaves=leaves,
                        visited=visited, worst_gap=worst, opens=opens, secs=time.time() - t0)
    if opens:
        return dict(p=p, ok=False, reason=f"open (float) x {len(opens)}", leaves=leaves, visited=visited,
                    worst_gap=worst, opens=opens, secs=time.time() - t0)
    return dict(p=p, ok=True, reason="covered", leaves=leaves, visited=visited, depth=maxd, secs=time.time() - t0,
                rec=rec, W=[[int(W[r, c]) for c in range(3)] for r in range(4)])


if __name__ == "__main__":
    src = sys.argv[1]
    p = tuple(int(v) for v in sys.argv[2].split(","))
    maxdepth = int(sys.argv[3]) if len(sys.argv) > 3 else 14
    scale = float(sys.argv[4]) if len(sys.argv) > 4 else 1.0
    print(certify(src, p, maxdepth, scale), flush=True)
