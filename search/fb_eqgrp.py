"""Equal radii: multi-start SLP over tables invariant under a finite group G of affine maps of T^3.

Generalises fb_eqsym.py (G = <P>, P: (x,y,z) -> (z,x,y), which gave the Lean Eq16). An orbit type is a point
x0 + V y of a G-fixed affine subspace (y free); its orbit is {g(x0 + V y)} with duplicates mod 1 removed at a
generic y. The table is C = T y + c0 (mod 1), and every LP row a of the fast equal-radius SLP becomes a @ T.

Groups (linear part contains P; P31 = screw x -> Px + (1/3,2/3,0), orbits of 3, no fixed diagonal):
  P   : <P>                         orbit types  g (generic, 3), d (diagonal (t,t,t), 1)
  S6  : <P, -I>                     g (6), d (+-(t,t,t), 2), o (0), b ((1/2,1/2,1/2)), e ((1/2,0,0)-orbit, 3),
                                    f ((1/2,1/2,0)-orbit, 3)
  D3  : <P, (x,y,z)->(y,x,z)>       g (6), m (mirror x=y: (s,s,u), 3), d (diagonal, 1)
usage: fb_eqgrp.py <group> <orbit types, e.g. egg> <seed0> <nstarts>     env MAXN2=14 ACCEPT=0.999
"""
import itertools
import os
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix

from fb_eqslp import EDir, primitive_dirs, merit, grad_R, tdmin  # noqa: E402

P = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], float)
S = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]], float)
h = 0.5
Z3 = np.zeros(3)
GROUPS = {                                  # generators (A, t): x -> A x + t (mod 1)
    "E": [],
    "Tt": [(P, Z3), (np.diag([-1.0, -1.0, 1.0]), Z3)],                        # tetrahedral rotations, order 12
    "Th": [(P, Z3), (np.diag([-1.0, -1.0, 1.0]), Z3), (-np.eye(3), Z3)],     # order 24
    "O": [(P, Z3), (np.array([[0.0, 1, 0], [-1, 0, 0], [0, 0, 1]]), Z3)],   # cube rotations, order 24
    "I": [(-np.eye(3), Z3)],                             # inversion only: generic pairs, 8 fixed half-lattice points
    "R2": [(np.diag([-1.0, -1.0, 1.0]), Z3)],          # 2-fold axis along z: generic pairs
    "T": [(np.eye(3), np.array([h, h, h]))],             # body-centring translation only: pairs                                             # trivial group: every ball free (3 params each)
    "P": [(P, Z3)],
    "S6": [(P, Z3), (-np.eye(3), Z3)],
    "D3": [(P, Z3), (S, Z3)],
    "PB": [(P, Z3), (np.eye(3), np.array([h, h, h]))],   # <P> x body-centring translation: orbits 6, diagonal pairs 2
    "D3d": [(P, Z3), (-np.eye(3), Z3), (S, Z3)],       # -3m, order 12
    "P31": [(P, np.array([1 / 3, 2 / 3, 0]))],           # screw: g^3 = translation by (1,1,1) = identity mod 1
    "P31i": [(P, np.array([1 / 3, 2 / 3, 0])), (-np.eye(3), Z3)],
}
TYPES = {
    "g": (np.zeros(3), np.eye(3)),
    "d": (np.zeros(3), np.ones((3, 1))),
    "m": (np.zeros(3), np.array([[1.0, 0], [1, 0], [0, 1]])),
    "a": (np.zeros(3), np.array([[1.0], [0], [0]])),                       # coordinate axis (t,0,0)
    "c": (np.array([0, h, h]), np.array([[1.0], [0], [0]])),               # axis through (0,1/2,1/2)
    "k": (np.zeros(3), np.array([[1.0, 0], [0, 1], [0, 0]])),              # coordinate plane z = 0
    "o": (np.zeros(3), np.zeros((3, 0))),
    "b": (np.array([h, h, h]), np.zeros((3, 0))),
    "e": (np.array([h, 0, 0]), np.zeros((3, 0))),
    "f": (np.array([h, h, 0]), np.zeros((3, 0))),
}


def elements(gens):
    same = lambda a, b: np.allclose(a[0], b[0]) and np.abs(((a[1] - b[1] + .5) % 1) - .5).max() < 1e-9
    els = [(np.eye(3), Z3)]
    frontier = list(els)
    while frontier:
        nxt = []
        for A, t in frontier:
            for g, u in gens:
                e = (g @ A, (g @ t + u) % 1)
                if not any(same(e, E) for E in els):
                    els.append(e)
                    nxt.append(e)
        frontier = nxt
        assert len(els) < 200, "group not finite mod 1"
    return els


def build(group, spec, rng):
    els = elements(GROUPS[group])
    rows, c0, n = [], [], 0
    blocks = []
    for t in spec:
        x0, V = TYPES[t]
        k = V.shape[1]
        y = rng.random(k)
        pts, maps = [], []
        for A, tr in els:
            q = (A @ (x0 + V @ y) + tr) % 1
            if not any(np.abs(((q - u + .5) % 1) - .5).max() < 1e-9 for u in pts):
                pts.append(q)
                maps.append((A, tr))
        blocks.append((x0, V, maps, n, k))
        n += k
    T = []
    for x0, V, maps, off, k in blocks:
        for A, tr in maps:
            B = np.zeros((3, n))
            B[:, off:off + k] = A @ V
            T.append(B)
            c0.append(A @ x0 + tr)
    return np.vstack(T), np.concatenate(c0), n


def slp(T, c0, y, r, dirs, iters=150, tau=0.02, GAP=1e-5, target=0.99):
    n, m = len(y), T.shape[0] // 3
    pos = lambda yy: ((T @ yy + c0).reshape(m, 3)) % 1
    C = pos(y)
    window = 0.25 * r
    worst, mingap, cons, pg = merit(dirs, C, r, window)
    score = worst if mingap > GAP / 2 else 9
    for it in range(iters):
        if worst < target and mingap > GAP / 2:
            break
        nrow = sum(len(c[1]) for c in cons) + len(pg)
        A = lil_matrix((nrow, 3 * m + 2))
        bb = np.zeros(nrow)
        k = 0
        for d, R, ids, Pp, O in cons:
            if not len(R):
                continue
            g3 = grad_R(Pp, O, R) @ d.E
            for t in range(len(R)):
                for q in range(3):
                    i = ids[t, q]
                    A[k, 3 * i:3 * i + 3] = A[k, 3 * i:3 * i + 3].toarray()[0] + g3[t, q]
                A[k, 3 * m] = -1.0
                A[k, 3 * m + 1] = r
                bb[k] = r - R[t]
                k += 1
        for gap, i, j, u in pg:
            if i != j:
                A[k, 3 * i:3 * i + 3] = -u
                A[k, 3 * j:3 * j + 3] = u
            A[k, 3 * m] = 2.0
            bb[k] = gap - GAP
            k += 1
        A = csr_matrix(A[:k])
        Ax = np.hstack([(A[:, :3 * m] @ T), A[:, 3 * m:].toarray()])
        cost = np.zeros(n + 2); cost[-1] = -1.0
        res = linprog(cost, A_ub=Ax, b_ub=bb[:k], bounds=[(-tau, tau)] * (n + 1) + [(None, None)], method="highs")
        if res.status != 0:
            tau /= 2
            if tau < 1e-7:
                break
            continue
        y2, r2 = y + res.x[:n], r + res.x[n]
        C2 = pos(y2)
        w2, g2, cons2, pg2 = merit(dirs, C2, r2, window)
        s2 = w2 if g2 > GAP / 2 else 9
        if s2 < score:
            y, C, r, worst, mingap, cons, pg, score = y2, C2, r2, w2, g2, cons2, pg2, s2
            tau = min(tau * 1.5, 0.05)
        else:
            tau /= 2
            if tau < 1e-7:
                break
    return y, C, r, worst, mingap


if __name__ == "__main__":
    group, spec = sys.argv[1], sys.argv[2]
    seed0, nst = int(sys.argv[3]), int(sys.argv[4])
    MAXN2 = int(os.environ.get("MAXN2", "14"))
    ACCEPT = float(os.environ.get("ACCEPT", "0.999"))
    dirs = [EDir(p) for p in primitive_dirs(MAXN2)]
    T, c0, n = build(group, spec, np.random.default_rng(12345))
    m = T.shape[0] // 3
    print(f"# group {group}, orbits {spec}: {m} balls, {n} params, {len(dirs)} dirs |p|^2<={MAXN2}", flush=True)
    t0, best = time.time(), 9
    for s in range(seed0, seed0 + nst):
        rng = np.random.default_rng(s)
        y = rng.random(n)
        if os.environ.get("INIT"):                      # jittered restarts around a saved solution (seed0: unjittered)
            y = np.load(os.environ["INIT"])["y"] + (rng.normal(size=n) * float(os.environ.get("JIT", "0.01")) if s > seed0 else 0)
        C = ((T @ y + c0).reshape(m, 3)) % 1
        dm = tdmin(C)
        if dm < 1e-3:
            continue
        y, C, r, w, g = slp(T, c0, y, dm / 2 * 0.999, dirs, iters=int(os.environ.get("ITERS", "150")))
        best = min(best, w if g > 0 else 9)
        flag = ""
        if (w < ACCEPT or os.environ.get("SAVEALL")) and g > 0:
            np.savez(f"../results/fewballs/eqgrp-{group}-{spec}-s{s}.npz", C=C, r=r, y=y)
            flag = "  <-- SAVED"
        print(f"  seed {s}: RATIO_W {w:.6f} r {r:.5f} mingap {g:+.1e} (best {best:.6f}) [{time.time()-t0:.0f}s]{flag}",
              flush=True)
