"""d = 4 few-balls optimiser: SLP on POWER-DIAGRAM vertices of the projected balls.

A rational subspace V (spanned by k integer vectors; k = 1 lines, k = 2 planes) is blocked iff the
projections of the balls onto V^perp (dimension q = 4 - k) cover it.  With power distances
pi_i(x) = |x - x_i|^2 - r_i^2 (negative exactly inside ball i), the uncovered set is
{ min_i pi_i >= 0 }, and min_i pi_i restricted to a power cell is convex, so its maximum is attained
at a vertex of the power diagram.  Hence: V is blocked  <=>  every power-diagram vertex has
min power value < 0.  This is EXACT for unequal radii (unlike the additive hole) and the vertices
come from the lower hull of the lifted points (x_i, |x_i|^2 - r_i^2) in q+1 dimensions (Qhull).

Vertex value pi_v and its gradient: the vertex solves |v - x_j|^2 - w_j = pi for the q+1 balls of
its cell; implicit differentiation gives d pi = sum_j lam_j ( -2 (v - x_j) . dx_j - 2 r_j dr_j ),
lam = -J^{-T} e_last, J = [2 (v - x_j)^T, -1].

LP per iteration: maximise s subject to  pi_t + grad . D <= -2 rbar_t s  (near-critical vertices),
pair gaps >= GAP, trust region, skeleton balls frozen.  s is a (roughly additive) margin.

    python3 -u code/fb_slp4.py scan            # skeleton: which subspaces are open
"""
import itertools
import math
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
from scipy.spatial import ConvexHull

import d4lib as L  # noqa: E402

SLOW = bool(__import__('os').environ.get('FB4_SLOW'))
RMAX = 0.5          # radius cap (lambda_1 / 2); fb_slp4L sets it for a general lattice
OFF4 = np.array(list(itertools.product((-1, 0, 1), repeat=4)), float)


def _hull(lift):
    """lifted lower hull; on a Qhull topology error (degenerate, highly symmetric input) retry joggled (QJ)"""
    try:
        return ConvexHull(lift)
    except Exception:
        return ConvexHull(lift, qhull_options="QJ Pp")


class Sub:
    """rational subspace V = span(vecs) (integer), projection onto V^perp with a lattice basis"""

    def __init__(self, vecs):
        vecs = [tuple(int(x) for x in v) for v in vecs]
        self.vecs = vecs
        k = len(vecs)
        q = 4 - k
        self.q = q
        U = np.array(L.unimodular_completion(vecs), float)   # columns: vecs span, then completion
        B = U.T
        V = np.array(vecs, float)
        # orthonormal frame E (q x 4) of V^perp
        Q, _ = np.linalg.qr(np.vstack([V, np.eye(4)]).T)
        E = Q[:, k:4].T
        self.E = E
        comp = B[k:]
        self.Lb = (comp @ E.T).T                      # (q x q) columns: projected lattice basis
        # reduce the basis (LLL) for a compact cell
        self.Lb = L.lll(self.Lb.copy())
        self.Linv = np.linalg.inv(self.Lb)
        rng_ = (-1, 0, 1) if __import__("os").environ.get("TILE3") else (-2, -1, 0, 1, 2)
        self.T = (np.array(list(itertools.product(rng_, repeat=q)), float) @ self.Lb.T)

    def vertices(self, C, r):
        """power vertices with centre in the fundamental cell: (pi, v, ids(q+1), X(q+1,q)).
        Batched version of vertices_py (one stacked solve for all lower facets); FB4_SLOW=1 forces the reference."""
        if SLOW:
            return self.vertices_py(C, r)
        q = self.q
        X = C @ self.E.T
        ab = X @ self.Linv.T
        ab -= np.floor(ab)
        X = ab @ self.Lb.T
        P = (X[:, None, :] + self.T[None]).reshape(-1, q)
        ids = np.repeat(np.arange(len(C)), len(self.T))
        rr = np.repeat(r, len(self.T))
        lift = np.hstack([P, ((P ** 2).sum(1) - rr ** 2)[:, None]])
        hull = _hull(lift)
        low = hull.equations[:, q] < -1e-12
        simp = hull.simplices[low]
        Xs = P[simp]                                      # (F, q+1, q)
        ws = rr[simp] ** 2                                # (F, q+1)
        A = 2 * (Xs[:, 1:] - Xs[:, :1])                   # (F, q, q)
        nrm = (Xs[:, 1:] ** 2).sum(2) - ws[:, 1:] - ((Xs[:, 0] ** 2).sum(1) - ws[:, 0])[:, None]
        det = np.linalg.det(A)
        ok = np.abs(det) > 1e-14
        A, nrm, Xs, ws, simp = A[ok], nrm[ok], Xs[ok], ws[ok], simp[ok]
        if len(A) == 0:
            return np.array([]), [], [], []
        v = np.linalg.solve(A, nrm[..., None])[..., 0]    # (F, q)
        c = v @ self.Linv.T
        inc = np.all((c >= 0) & (c < 1), axis=1)
        v, Xs, ws, simp = v[inc], Xs[inc], ws[inc], simp[inc]
        if len(v) == 0:
            return np.array([]), [], [], []
        pi = ((v - Xs[:, 0]) ** 2).sum(1) - ws[:, 0]
        mins = np.empty(len(v))                           # chunked: (V x P) can exceed memory at large m
        ch = max(1, int(2e7 // max(1, len(P))))
        for a in range(0, len(v), ch):
            mins[a:a + ch] = (((v[a:a + ch, None, :] - P[None, :, :]) ** 2).sum(-1) - rr[None, :] ** 2).min(1)
        good = np.where(mins >= pi - 1e-9)[0]
        return pi[good], list(v[good]), list(ids[simp[good]]), list(Xs[good])

    def vertices_py(self, C, r):
        """power vertices with centre in the fundamental cell: (pi, v, ids(q+1), X(q+1,q))"""
        q = self.q
        X = C @ self.E.T
        ab = X @ self.Linv.T
        ab -= np.floor(ab)
        X = ab @ self.Lb.T
        P = (X[:, None, :] + self.T[None]).reshape(-1, q)
        ids = np.repeat(np.arange(len(C)), len(self.T))
        rr = np.repeat(r, len(self.T))
        lift = np.hstack([P, ((P ** 2).sum(1) - rr ** 2)[:, None]])
        hull = _hull(lift)
        low = hull.equations[:, q] < -1e-12             # lower facets (normal points down in lift)
        simp = hull.simplices[low]
        out_pi, out_v, out_ids, out_X = [], [], [], []
        for s in simp:
            Xs = P[s]; ws = rr[s] ** 2
            A = 2 * (Xs[1:] - Xs[0])
            b = ((Xs[1:] ** 2).sum(1) - ws[1:]) - ((Xs[0] ** 2).sum() - ws[0])
            try:
                v = np.linalg.solve(A, b)
            except np.linalg.LinAlgError:
                continue
            c = v @ self.Linv.T
            if np.any(c < 0) or np.any(c >= 1):
                continue
            pi = ((v - Xs[0]) ** 2).sum() - ws[0]
            out_pi.append(pi); out_v.append(v); out_ids.append(ids[s]); out_X.append(Xs)
        if not out_pi:
            return np.array([]), [], [], []
        # validate: a genuine power vertex has min power over ALL tiled balls equal to its own value
        Vv = np.array(out_v)
        mins = (((Vv[:, None, :] - P[None, :, :]) ** 2).sum(-1) - rr[None, :] ** 2).min(1)
        good = mins >= np.array(out_pi) - 1e-9
        idx = np.where(good)[0]
        return (np.array(out_pi)[idx], [out_v[i] for i in idx], [out_ids[i] for i in idx],
                [out_X[i] for i in idx])

    def grad(self, v, idsv, Xs, r, m):
        q = self.q
        J = np.hstack([2 * (v[None, :] - Xs), -np.ones((q + 1, 1))])
        try:
            lam = -np.linalg.solve(J.T, np.eye(q + 1)[-1])
        except np.linalg.LinAlgError:
            return None
        g = np.zeros(5 * m)
        for j in range(q + 1):
            i = idsv[j]
            g[4 * i:4 * i + 4] += lam[j] * (-2 * (v - Xs[j]) @ self.E)
            g[4 * m + i] += lam[j] * (-2 * r[i])
        return g


def pairs(C, r, window):
    out = []
    m = len(C)
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)
    for o in OFF4:
        DD = D + o
        Ln = np.sqrt((DD ** 2).sum(-1))
        mask = (Ln - r[:, None] - r[None, :] < window)
        mask &= np.triu(np.ones((m, m), bool), 1) | (np.eye(m, dtype=bool) & bool(o.any()))
        for i, j in zip(*np.where(mask)):
            if i == j and not o.any():
                continue
            out.append((Ln[i, j] - r[i] - r[j], i, j, DD[i, j] / Ln[i, j]))
    return out


def merit(subs, C, r, window, cap=None):
    worst = -9.0
    cons = []
    for S in subs:
        pi, vs, ids, Xs = S.vertices(C, r)
        if len(pi) == 0:
            continue
        # additive-ish depth for reporting: sqrt(pi + r0^2) - r0 of the first ball
        worst = max(worst, float(pi.max()))
        sel = np.where(pi > -window)[0]
        if cap is not None and len(sel) > cap:          # keep only the cap deepest vertices of this subspace
            sel = sel[np.argsort(-pi[sel])[:cap]]
        for t in sel:
            cons.append((S, pi[t], vs[t], ids[t], Xs[t]))
    pg = pairs(C, r, 0.02)
    mingap = min([g for g, *_ in pg], default=1.0)
    return worst, mingap, cons, pg


def slp(C, r, subs, frozen, iters=100, tau=0.01, GAP=1e-4, window=0.02, log=print, target=-1e-3, cap=None,
        weighted=True):
    """weighted=True: margin pi <= -2 rbar s (historical); False: minimise max pi itself, consistent with the
    acceptance test (the weighted LP can prefer steps that raise max pi and then stalls)."""
    C = C.copy() % 1
    m = len(C)
    worst, mingap, cons, pg = merit(subs, C, r, window, cap)
    score = worst if mingap > GAP / 2 else 9
    for it in range(iters):
        if worst < target and mingap > GAP / 2:
            break
        rows, b = [], []
        for S, pi, v, ids, Xs in cons:
            g = S.grad(v, ids, Xs, r, m)
            if g is None:
                continue
            rbar = r[ids].mean() if weighted else 0.5
            rows.append(np.append(g, 2 * rbar)); b.append(-pi)
        for gap, i, j, u in pg:
            row = np.zeros(5 * m + 1)
            if i != j:
                row[4 * i:4 * i + 4] -= u; row[4 * j:4 * j + 4] += u
            row[4 * m + i] += 1; row[4 * m + j] += 1
            rows.append(row); b.append(gap - GAP)
        cost = np.zeros(5 * m + 1); cost[-1] = -1
        bnds = []
        for i in range(m):
            bnds += [(0, 0)] * 4 if frozen[i] else [(-tau, tau)] * 4
        bnds += [(0, 0) if frozen[i] else (max(-tau, min(0.004 - r[i], 0.0)), min(tau, RMAX - r[i])) for i in range(m)]
        bnds += [(None, None)]
        res = linprog(cost, A_ub=csr_matrix(np.array(rows)), b_ub=np.array(b), bounds=bnds, method="highs")
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        C2 = (C + res.x[:4 * m].reshape(m, 4)) % 1
        r2 = r + res.x[4 * m:5 * m]
        w2, g2, cons2, pg2 = merit(subs, C2, r2, window, cap)
        s2 = w2 if g2 > GAP / 2 else 9
        if s2 < score:
            C, r, worst, mingap, cons, pg, score = C2, r2, w2, g2, cons2, pg2, s2
            tau = min(tau * 1.5, 0.05)
        else:
            tau /= 2
            if tau < 1e-7:
                break
        if log and it % 5 == 0:
            log(f"    it {it}: worst pi {worst:+.3e} mingap {mingap:+.1e} tau {tau:.1e} cons {len(cons)} m {m}")
    return C, r, worst, mingap


def orbit_dirs(rep):
    """all primitive directions (canonical sign) in the signed-permutation orbit of rep"""
    out = set()
    for perm in itertools.permutations(range(4)):
        for sg in itertools.product((1, -1), repeat=4):
            z = tuple(sg[i] * rep[perm[i]] for i in range(4))
            if not any(z):
                continue
            first = next(x for x in z if x != 0)
            if first < 0:
                z = tuple(-x for x in z)
            out.add(z)
    return sorted(out)


def line_subs(maxn2, minn2=1):
    return [Sub([z]) for orb in L.primitive_orbits(4, maxn2, minn2) for z in orbit_dirs(orb)]


if __name__ == "__main__":
    C, r = L.s1_holes()
    C, r = np.array(C, float), np.array(r, float)
    t0 = time.time()
    for n2 in range(1, 21):
        orbs = L.primitive_orbits(4, n2, n2)
        for orb in orbs:
            rep = orb if isinstance(orb[0], (int, np.integer)) else orb[0]
            S = Sub([tuple(int(x) for x in rep)])
            pi, *_ = S.vertices(C, r)
            print(f"line {tuple(rep)}: max power value {pi.max():+.5f}  ({'OPEN' if pi.max() >= 0 else 'closed'})",
                  flush=True)
    print(f"[{time.time()-t0:.0f}s]")


def total_hole(subs, C, r):
    s, cons = 0.0, []
    for S in subs:
        pi, vs, ids, Xs = S.vertices(C, r)
        for t in np.where(pi > -0.002)[0]:
            cons.append((S, pi[t], vs[t], ids[t], Xs[t]))
        s += float(np.clip(pi, 0, None).sum())
    return s, cons


def slp_l1(C, r, subs, frozen, iters=30, tau=0.01, GAP=1e-4, log=print):
    """L1 version: minimise the TOTAL positive power over all tracked vertices (progress everywhere,
    even when the worst hole is out of reach of the free balls)."""
    C = C.copy() % 1
    m = len(C)
    tot, cons = total_hole(subs, C, r)
    pg = pairs(C, r, 0.02)
    for it in range(iters):
        if tot <= 0:
            break
        nv = len(cons)
        nvar = 5 * m + nv
        rows, b = [], []
        for k, (S, pi, v, ids, Xs) in enumerate(cons):
            g = S.grad(v, ids, Xs, r, m)
            if g is None:
                g = np.zeros(5 * m)
            row = np.zeros(nvar); row[:5 * m] = g; row[5 * m + k] = -1
            rows.append(row); b.append(-pi)
        for gap, i, j, u in pg:
            row = np.zeros(nvar)
            if i != j:
                row[4 * i:4 * i + 4] -= u; row[4 * j:4 * j + 4] += u
            row[4 * m + i] += 1; row[4 * m + j] += 1
            rows.append(row); b.append(gap - GAP)
        cost = np.zeros(nvar); cost[5 * m:] = 1.0
        bnds = []
        for i in range(m):
            bnds += [(0, 0)] * 4 if frozen[i] else [(-tau, tau)] * 4
        bnds += [(0, 0) if frozen[i] else (max(-tau, min(0.004 - r[i], 0.0)), min(tau, RMAX - r[i])) for i in range(m)]
        bnds += [(0, None)] * nv
        res = linprog(cost, A_ub=csr_matrix(np.array(rows)), b_ub=np.array(b), bounds=bnds, method="highs")
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        C2 = (C + res.x[:4 * m].reshape(m, 4)) % 1
        r2 = r + res.x[4 * m:5 * m]
        tot2, cons2 = total_hole(subs, C2, r2)
        pg2 = pairs(C2, r2, 0.02)
        if tot2 < tot and min([g_ for g_, *_ in pg2], default=1) > GAP / 2:
            C, r, tot, cons, pg = C2, r2, tot2, cons2, pg2
            tau = min(tau * 1.5, 0.05)
        else:
            tau /= 2
            if tau < 1e-7:
                break
        if log and it % 3 == 0:
            log(f"    L1 it {it}: total positive power {tot:.4e}  tracked {len(cons)}  tau {tau:.1e}")
    return C, r, tot
