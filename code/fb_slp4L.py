"""d = 4 on a GENERAL lattice Lambda = B Z^4 (det B = 1): balls with centres B y (y in [0,1)^4, lattice coordinates).

Thin layer over fb_slp4: a line direction is an integer p (physical Bp); the balls project onto (Bp)^perp, where the
lattice projects to the 3-D lattice spanned by the projections of B u (u a unimodular completion of p).  SubL wraps
fb_slp4.Sub: vertices(y, r) evaluates the physical points y B^T, grad pulls the centre gradient back through B.
fb_slp4.slp then runs unchanged in lattice coordinates once F.pairs is replaced by the metric version pairsL and
F.RMAX = lambda_1 / 2.

    use(B)                      # install B (sets F.pairs, F.RMAX)
    subs = line_subs_L(B, R2)   # primitive integer p with |Bp|^2 <= R2, one per +-p
"""
import itertools

import numpy as np

import fb_slp4 as F
import d4lib as L

OFF4 = np.array(list(itertools.product((-1, 0, 1), repeat=4)), float)
_B = np.eye(4)


class SubL(F.Sub):
    def __init__(self, p, B):
        p = tuple(int(x) for x in p)
        self.vecs = [p]
        self.q = 3
        self.B = B
        U = np.array(L.unimodular_completion([p]), float)        # columns: p, then completion
        w = B @ np.array(p, float)
        Q, _ = np.linalg.qr(np.vstack([w, np.eye(4)]).T)
        self.E = Q[:, 1:4].T                                    # orthonormal frame of (Bp)^perp
        comp = (B @ U)[:, 1:]                                   # physical completion vectors
        self.Lb = L.lll((self.E @ comp).copy())                 # projected lattice basis (columns)
        self.Linv = np.linalg.inv(self.Lb)
        rng_ = (-1, 0, 1) if __import__("os").environ.get("TILE3") else (-2, -1, 0, 1, 2)
        self.T = np.array(list(itertools.product(rng_, repeat=3)), float) @ self.Lb.T

    def vertices(self, C, r):
        return F.Sub.vertices(self, C @ self.B.T, r)

    def grad(self, v, idsv, Xs, r, m):
        g = F.Sub.grad(self, v, idsv, Xs, r, m)
        if g is None:
            return None
        for i in range(m):                                      # d(phys) = B d(y)  ->  g_y = g_phys B
            g[4 * i:4 * i + 4] = g[4 * i:4 * i + 4] @ self.B
        return g


def pairsL(C, r, window):
    """close pairs in the metric of B: (gap, i, j, u_y) with u_y = (unit physical vector) B, so that
    d gap = u_y . (dy_i - dy_j) - dr_i - dr_j (same convention as fb_slp4.pairs; checked by finite differences)"""
    out = []
    m = len(C)
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)
    for o in OFF4:
        X = (D + o) @ _B.T
        Ln = np.sqrt((X ** 2).sum(-1))
        mask = (Ln - r[:, None] - r[None, :] < window)
        mask &= np.triu(np.ones((m, m), bool), 1) | (np.eye(m, dtype=bool) & bool(o.any()))
        for i, j in zip(*np.where(mask)):
            if i == j and not o.any():
                continue
            u = X[i, j] / Ln[i, j]
            out.append((Ln[i, j] - r[i] - r[j], i, j, u @ _B))
    return out


def lambda1(B, R=3):
    best = 9.0
    for n in itertools.product(range(-R, R + 1), repeat=4):
        if any(n):
            best = min(best, float(np.linalg.norm(B @ np.array(n, float))))
    return best


def use(B):
    global _B
    _B = np.asarray(B, float)
    F.pairs = pairsL
    F.RMAX = lambda1(_B) / 2 - 1e-4
    return F.RMAX


def line_subs_L(B, R2, minR2=0.0):
    out = []
    lim = int(np.ceil(np.sqrt(R2) * np.abs(np.linalg.inv(B)).sum(1).max())) + 1
    seen = set()
    for p in itertools.product(range(-lim, lim + 1), repeat=4):
        if not any(p) or np.gcd.reduce([abs(x) for x in p]) != 1:
            continue
        first = next(x for x in p if x)
        if first < 0:
            continue
        n2 = float(np.sum((B @ np.array(p, float)) ** 2))
        if minR2 < n2 <= R2 and p not in seen:
            seen.add(p)
            out.append((n2, p))
    out.sort()
    return [SubL(p, B) for _, p in out]


def lattices():
    """named det-1 bases (columns)"""
    out = {"Z4": np.eye(4)}
    D4 = np.array([[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [0, 0, 1, 1]], float).T
    G_A4 = 2 * np.eye(4) - np.eye(4, k=1) - np.eye(4, k=-1)
    A4 = np.linalg.cholesky(G_A4).T                             # columns with Gram G_A4
    A4s = np.linalg.cholesky(np.linalg.inv(G_A4)).T
    for name, B in (("D4", D4), ("A4", A4), ("A4star", A4s)):
        out[name] = B / abs(np.linalg.det(B)) ** 0.25
    return out


def slp_l1_sparse(C, r, subs, iters=10, tau=0.01, GAP=2e-5, thr=-0.002, log=print):
    """fb_slp4.slp_l1 with a SPARSE LP (each vertex row touches 4 balls): minimise the total positive power over
    all vertices with pi > thr (slack per vertex), pair gaps >= GAP, trust region tau."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    C = C.copy() % 1
    m = len(C)
    tot, cons = F.total_hole(subs, C, r)
    pg = F.pairs(C, r, 0.02)
    for it in range(iters):
        if tot <= 0:
            break
        nv = len(cons)
        nvar = 5 * m + nv
        I, J, V, b = [], [], [], []
        row = 0
        for k, (S, pi, v, ids, Xs) in enumerate(cons):
            g = S.grad(v, ids, Xs, r, m)
            if g is not None:
                nz = np.nonzero(g)[0]
                I += [row] * len(nz); J += list(nz); V += list(g[nz])
            I.append(row); J.append(5 * m + k); V.append(-1.0)
            b.append(-pi); row += 1
        for gap, i, j, u in pg:
            if i != j:
                for t in range(4):
                    I += [row, row]; J += [4 * i + t, 4 * j + t]; V += [-u[t], u[t]]
            I += [row, row]; J += [4 * m + i, 4 * m + j]; V += [1.0, 1.0]
            b.append(gap - GAP); row += 1
        A = coo_matrix((V, (I, J)), shape=(row, nvar)).tocsr()
        cost = np.zeros(nvar); cost[5 * m:] = 1.0
        bnds = [(-tau, tau)] * (4 * m)
        bnds += [(max(-tau, min(0.004 - r[i], 0.0)), min(tau, F.RMAX - r[i])) for i in range(m)]
        bnds += [(0, None)] * nv
        res = linprog(cost, A_ub=A, b_ub=np.array(b), bounds=bnds, method="highs")
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        C2 = (C + res.x[:4 * m].reshape(m, 4)) % 1
        r2 = r + res.x[4 * m:5 * m]
        tot2, cons2 = F.total_hole(subs, C2, r2)
        pg2 = F.pairs(C2, r2, 0.02)
        if tot2 < tot and min([g_ for g_, *_ in pg2], default=1) > GAP / 2:
            C, r, tot, cons, pg = C2, r2, tot2, cons2, pg2
            tau = min(tau * 1.5, 0.05)
        else:
            tau /= 2
            if tau < 1e-7:
                break
        if log:
            log(f"    L1 it {it}: total positive power {tot:.4e} tracked {len(cons)} tau {tau:.1e}")
    return C, r, tot


def _sym_basis():
    """9 symmetric traceless 4x4 directions (orthonormal in Frobenius norm)"""
    out = []
    for i in range(4):
        for j in range(i + 1, 4):
            S = np.zeros((4, 4)); S[i, j] = S[j, i] = 1 / np.sqrt(2); out.append(S)
    for k in range(3):
        S = np.zeros((4, 4)); S[k, k] = 1; S[k + 1, k + 1] = -1; out.append(S / np.sqrt(2))
    return out


def shrink_to_disjoint(C, r, B, GAP=2e-5):
    """radii reduced just enough that all balls are disjoint in the metric of B (and within lambda1/2)"""
    r = r.copy()
    cap = lambda1(B) / 2 - 1e-4
    r = np.minimum(r, cap)
    old = _B
    use(B)
    for _ in range(200):
        pg = pairsL(C, r, 0.0)
        bad = [(g, i, j) for g, i, j, _u in pg if g < GAP]
        if not bad:
            break
        for g, i, j in bad:
            k = i if r[i] >= r[j] else j
            r[k] = max(r[k] + g - 2 * GAP, 0.0)
    use(old)
    return r


def shape_step(C, r, B, r2, eps=2e-3, steps=(0.02, 0.01, 0.005), objective="total", log=print):
    """one finite-difference descent step on the lattice shape: B' = (I + t S) B / det^(1/4), S symmetric traceless.
    objective 'total' (sum of positive power over |Bp|^2 <= r2) or 'max'.  Returns (B, r, value)."""
    def value(Bx, rx):
        use(Bx)
        subs = line_subs_L(Bx, r2)
        if objective == "total":
            return F.total_hole(subs, C, rx)[0]
        return max(float(S.vertices(C, rx)[0].max()) for S in subs if len(S.vertices(C, rx)[0]))

    def move(S, t):
        Bx = (np.eye(4) + t * S) @ B
        return Bx / abs(np.linalg.det(Bx)) ** 0.25

    f0 = value(B, r)
    g = []
    for S in _sym_basis():
        Bx = move(S, eps)
        g.append((value(Bx, shrink_to_disjoint(C, r, Bx)) - f0) / eps)
    g = np.array(g)
    if np.linalg.norm(g) == 0:
        use(B); return B, r, f0
    D = -sum(gi * S for gi, S in zip(g / np.linalg.norm(g), _sym_basis()))
    best = (f0, B, r)
    for t in steps:
        Bx = move(D, t)
        rx = shrink_to_disjoint(C, r, Bx)
        fx = value(Bx, rx)
        if log:
            log(f"      shape t={t}: {objective} {fx:.4e} (from {f0:.4e})")
        if fx < best[0]:
            best = (fx, Bx, rx)
            break
    use(best[1])
    return best[1], best[2], best[0]
