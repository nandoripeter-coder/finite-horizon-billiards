"""Equal-radius SLP, fast: holes = Delaunay circumcentres.

For EQUAL disks of radius r, the uncovered set of a projected plane is nonempty iff some Delaunay
triangle of the projected centres (with lattice translates) has circumradius >= r, and the deepest
holes are exactly those circumcentres.  So the covering constraint per direction is
        R_t(C) <= r - s     for every Delaunay triangle t,
with the gradient of R_t from the implicit-function formula (as for the weighted vertices in
fb_slp).  Pair constraints |c_i - c_j + n| >= 2r + GAP.  One LP per iteration maximises s under a
trust region; step accepted if the true merit improves.

Merit reported as RATIO_W = max_t R_t / r over the working directions (feasible iff < 1).

    python3 -u code/fb_eqslp.py polish START.npz TAG
    python3 -u code/fb_eqslp.py chain  START.npz TAG [seed]
"""
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import Delaunay
from scipy.sparse import lil_matrix, csr_matrix

from certify import Plane  # noqa: E402

OFF3 = np.array([(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)], float)
TILE = np.array([(j, k) for j in (-1, 0, 1) for k in (-1, 0, 1)], float)


def primitive_dirs(maxn2):
    import math
    out = []
    N = int(math.isqrt(maxn2)) + 1
    for a in range(0, N + 1):
        for b in range(-N, N + 1):
            for c in range(-N, N + 1):
                if (a, b, c) == (0, 0, 0) or a * a + b * b + c * c > maxn2:
                    continue
                if a == 0 and (b < 0 or (b == 0 and c < 0)):
                    continue
                if math.gcd(math.gcd(a, abs(b)), abs(c)) != 1:
                    continue
                out.append((a, b, c))
    return out


class EDir:
    def __init__(self, p):
        pl = Plane(p)
        pv = np.array(p, float); pv /= np.linalg.norm(pv)
        e1 = np.cross(pv, [1.0, 0, 0] if abs(pv[0]) < 0.9 else [0, 1.0, 0]); e1 /= np.linalg.norm(e1)
        self.E = np.stack([e1, np.cross(pv, e1)])
        self.L = np.stack([self.E @ np.array(pl.u, float), self.E @ np.array(pl.v, float)], 1)
        self.Linv = np.linalg.inv(self.L)
        self.p = tuple(p)

    def triangles(self, C):
        """(R, ball ids (T,3), site positions (T,3,2), centres (T,2)) for Delaunay triangles whose
        circumcentre lies in the fundamental cell."""
        X = C @ self.E.T
        ab = X @ self.Linv.T
        ab -= np.floor(ab)
        pts = (ab[:, None, :] + TILE[None]).reshape(-1, 2) @ self.L.T
        ids = np.repeat(np.arange(len(C)), len(TILE))
        tri = Delaunay(pts).simplices
        P = pts[tri]                                   # (T,3,2)
        a, b, c = P[:, 0], P[:, 1], P[:, 2]
        d = 2 * (a[:, 0] * (b[:, 1] - c[:, 1]) + b[:, 0] * (c[:, 1] - a[:, 1]) + c[:, 0] * (a[:, 1] - b[:, 1]))
        ok = np.abs(d) > 1e-14
        a2, b2, c2 = (a ** 2).sum(1), (b ** 2).sum(1), (c ** 2).sum(1)
        ox = (a2 * (b[:, 1] - c[:, 1]) + b2 * (c[:, 1] - a[:, 1]) + c2 * (a[:, 1] - b[:, 1])) / np.where(ok, d, 1)
        oy = (a2 * (c[:, 0] - b[:, 0]) + b2 * (a[:, 0] - c[:, 0]) + c2 * (b[:, 0] - a[:, 0])) / np.where(ok, d, 1)
        O = np.stack([ox, oy], 1)
        oab = O @ self.Linv.T
        inc = ok & np.all((oab >= 0) & (oab < 1), 1)
        R = np.linalg.norm(a - O, axis=1)
        return R[inc], ids[tri][inc], P[inc], O[inc]


def grad_R(P, O, R):
    """dR / d(site positions): (T,3,2).  Implicit function theorem on |o - p_k| = R."""
    U = (O[:, None, :] - P) / R[:, None, None]           # (T,3,2)
    J = np.concatenate([U, -np.ones((len(R), 3, 1))], 2)  # (T,3,3)
    try:
        w = -np.linalg.solve(np.transpose(J, (0, 2, 1)), np.tile([0, 0, 1.0], (len(R), 1))[..., None])[..., 0]
    except np.linalg.LinAlgError:
        return None
    # dR = sum_k w_k * (d g_k / d p_k . dp_k), g_k = |o - p_k| - R  ->  dg_k/dp_k = -U_k
    return -w[:, :, None] * U


def pairs(C, r, window):
    out = []
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)
    m = len(C)
    for o in OFF3:
        DD = D + o
        L = np.sqrt((DD ** 2).sum(-1))
        ii, jj = np.where((L - 2 * r < window) & (np.triu(np.ones((m, m), bool), 1) | (o.any() & np.eye(m, dtype=bool))))
        for i, j in zip(ii, jj):
            if i == j and not o.any():
                continue
            out.append((L[i, j] - 2 * r, i, j, DD[i, j] / L[i, j]))
    return out


def merit(dirs, C, r, window):
    worst = 0.0
    cons = []
    for d in dirs:
        R, ids, P, O = d.triangles(C)
        if len(R):
            worst = max(worst, float(R.max()) / r)
        sel = R > r - window
        cons.append((d, R[sel], ids[sel], P[sel], O[sel]))
    pg = pairs(C, r, window)
    mingap = min([g for g, *_ in pg], default=1.0)
    return worst, mingap, cons, pg


def slp(C, r, dirs, iters=80, tau=0.01, GAP=1e-5, window=None, log=print, target=0.99):
    C = C.copy() % 1
    m = len(C)
    window = window if window else 0.25 * r
    worst, mingap, cons, pg = merit(dirs, C, r, window)
    score = worst if mingap > GAP / 2 else 9
    for it in range(iters):
        if worst < target and mingap > GAP / 2:
            break
        nrow = sum(len(c[1]) for c in cons) + len(pg)
        A = lil_matrix((nrow, 3 * m + 2))
        b = np.zeros(nrow)
        k = 0
        for d, R, ids, P, O in cons:
            if not len(R):
                continue
            g2 = grad_R(P, O, R)                          # (T,3,2) wrt plane positions
            g3 = g2 @ d.E                                 # (T,3,3) wrt 3-D centres
            for t in range(len(R)):
                for q in range(3):
                    i = ids[t, q]
                    A[k, 3 * i:3 * i + 3] = A[k, 3 * i:3 * i + 3].toarray()[0] + g3[t, q]
                A[k, 3 * m] = -1.0                        # - dr
                A[k, 3 * m + 1] = r                       # + r * s  (s = relative margin)
                b[k] = r - R[t]
                k += 1
        for gap, i, j, u in pg:
            if i != j:
                A[k, 3 * i:3 * i + 3] = -u
                A[k, 3 * j:3 * j + 3] = u
            A[k, 3 * m] = 2.0
            b[k] = gap - GAP
            k += 1
        cost = np.zeros(3 * m + 2); cost[-1] = -1.0
        bnds = [(-tau, tau)] * (3 * m) + [(-tau, tau), (None, None)]
        res = linprog(cost, A_ub=csr_matrix(A[:k]), b_ub=b[:k], bounds=bnds, method="highs")
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        C2 = (C + res.x[:3 * m].reshape(m, 3)) % 1
        r2 = r + res.x[3 * m]
        w2, g2_, cons2, pg2 = merit(dirs, C2, r2, window)
        s2 = w2 if g2_ > GAP / 2 else 9
        if s2 < score:
            C, r, worst, mingap, cons, pg, score = C2, r2, w2, g2_, cons2, pg2, s2
            tau = min(tau * 1.5, 0.03)
        else:
            tau /= 2
            if tau < 1e-7:
                break
        if log and it % 5 == 0:
            log(f"    it {it}: RATIO_W {worst:.6f} r {r:.5f} mingap {mingap:+.1e} tau {tau:.1e} rows {k}")
    return C, r, worst, mingap


def tdmin(C):
    D = C[:, None, :] - C[None, :, :]; D -= np.round(D)
    d = np.sqrt((D ** 2).sum(-1)); np.fill_diagonal(d, 9); return d.min()


if __name__ == "__main__":
    mode, start, tag = sys.argv[1], sys.argv[2], sys.argv[3]
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    maxn2 = int(__import__("os").environ.get("MAXN2", "14"))
    rng = np.random.default_rng(seed)
    C = np.load(start)["C"] % 1
    r = tdmin(C) / 2 * 0.9995
    dirs = [EDir(p) for p in primitive_dirs(maxn2)]
    t0 = time.time()
    w, g, _, _ = merit(dirs, C, r, 0.25 * r)
    print(f"start m={len(C)} r={r:.5f} RATIO_W {w:.6f} [{time.time()-t0:.1f}s]", flush=True)
    if mode == "polish":
        C, r, w, g = slp(C, r, dirs, iters=int(sys.argv[5]) if len(sys.argv) > 5 else 80, target=float(__import__("os").environ.get("TARGET", "0.9")))
        print(f"polished RATIO_W {w:.6f} r {r:.5f} [{time.time()-t0:.0f}s]", flush=True)
        np.savez(f"results/fewballs/eqp-{tag}-m{len(C)}.npz", C=C, r=r)
    else:
        while True:
            m = len(C); done = False
            for k in rng.permutation(m)[:10]:
                keep = [i for i in range(m) if i != k]
                C2, r2, w2, g2 = slp(C[keep], r, dirs, iters=120, target=float(__import__("os").environ.get("ACCEPT", "0.995")), log=None)
                print(f"[{time.time()-t0:.0f}s] m={m}: delete {k} -> RATIO_W {w2:.6f} r {r2:.5f}", flush=True)
                if w2 < float(__import__("os").environ.get("ACCEPT", "0.995")) and g2 > 0:
                    C, r = C2, r2
                    np.savez(f"results/fewballs/eqc-{tag}-m{len(C)}.npz", C=C, r=r)
                    done = True
                    break
            if not done:
                print("chain stuck", flush=True); break
