"""Fast, GENERIC (structure-free) RATIO evaluator for d=3 candidate configurations.

Why this file exists
--------------------
`ratio.py` is honest but has two properties that make it unusable for the free-point
optimisation of PLAN-next (1):

  1. Its direction set is built from the COLLAPSE HYPERPLANES of a rank-1 lattice rule --
     it keeps only n with  M | n.(1,k1,k2).  A structureless centre set has no such
     structure, so that filter discards exactly the hyperplanes that might bind.  Using it
     on free points would be a fifth lying screen.
  2. It costs ~2.9 ms per direction at m=80 (frame, unimodular completion, Gauss reduction
     and a Delaunay triangulation, all recomputed per call), i.e. ~15 s per evaluation.

Design
------
Everything that depends only on p is precomputed once (`DirectionSet`); everything that
depends on C is vectorised; and the exact covering radius is computed for only the handful
of directions that a cheap upper bound cannot rule out.

Two upper bounds on mu_p are used to prune (both from Theorem A', see our internal notes):

    (T)  mu_p <= (d-1) / (2 lambda_1(Z^3 ∩ p^perp))            = 1/lambda_1   -- static
    (G)  mu_p <= sqrt( (G_n/2)^2 + (|n|/(2|p|))^2 )   for any n ⊥ p           -- C-dependent

(T) is elementary and self-contained -- it needs no transference theorem.  Let L = pi_p(Z^3),
L* = Z^3 cap p^perp, w a shortest vector of L*.  Since w in L*, <x,w> is integral on L, so L
splits into fibres spaced 1/|w| apart, each carrying a 1-D lattice of spacing covol(L)|w|;
Pythagoras on the two orthogonal displacements gives mu <= (1/2)sqrt(1/|w|^2+(covol|w|)^2), and
2-D Hermite on L* gives covol(L)|w| <= (2/sqrt3)/|w|, whence mu <= sqrt(7/3)/(2 lambda_1).  It
is also sharper than the (d-1)/2 = 1 constant previously cited from transference, which shrinks
hcap from 1/r to 0.7638/r and the direction set by 0.7638^5 = 0.26.  Checked against exact
covering radii on 6000 random 2-D lattices (max ratio 0.9239) and on the project's own sets.

(G) is Pythagoras inside p^perp: the projected set lies on the trace lines of the
hyperplane family n^perp, which are spaced <= G_n apart, and along each such line it
contains pi_p(Z^3 ∩ n^perp), a 1-D lattice of spacing |n|/|p|.  Both bounds are genuine
upper bounds, so pruning against the running maximum is sound: a direction is skipped only
when it provably cannot beat a direction already evaluated exactly.

The surviving directions get the EXACT covering radius (Delaunay, `covrad.covering_radius`),
never a slack grid bound -- see the header of covrad.py for why slack bounds lied before.

Scope
-----
This is a SEARCH figure of merit, not a certificate.  Since 2026-07-30 the direction set IS
A'-complete for the C it was built for (`DirectionSet(r, C=...)`, verified by `check`), after
three defects were found in the enumeration -- see our internal notes.  There is no
`strict` flag; an earlier version of this docstring claimed one and none existed.  `pcap`
still truncates deliberately if you pass it.  Anything that comes out below 1 must still go
through `horizon3d_v2.verify` at the actual r, and then an exact rational certifier (which
does not exist yet for d=3).
"""

import math
import sys
import time

import numpy as np
from scipy.spatial import Delaunay

from covrad import _gauss_reduce
from horizon3d_v2 import (dot, igcd, kernel_basis, kernel_basis_for_projection,
                          primitive_vecs)
from search3d_v2 import frame


# ---------------------------------------------------------------- per-direction precompute

class _Dir:
    """Everything about a direction p that does not depend on C.

    `A` (2x3) maps a centre to LATTICE coordinates of pi_p(Z^3): tc = A @ c.
    `B` (2x2, columns = Gauss-reduced basis) maps lattice coordinates back to the plane.
    """

    __slots__ = ("p", "pn", "A", "B", "ns", "lam1")

    def __init__(self, p):
        self.p = p
        self.pn = math.sqrt(dot(p, p))
        self.ns = []          # indices of short integer n ⊥ p, shortest first
        self.lam1 = None      # |shortest such n| = lambda_1(Z^3 ∩ p^perp), if within hcap
        self.A = None
        self.B = None

    def build_projection(self):
        """Lazy: only directions that actually get evaluated need this."""
        if self.A is not None:
            return
        e1, e2 = frame(self.p)
        u, v = kernel_basis_for_projection(self.p)
        b1 = np.array([float(np.dot(u, e1)), float(np.dot(u, e2))])
        b2 = np.array([float(np.dot(v, e1)), float(np.dot(v, e2))])
        b1, b2 = _gauss_reduce(b1, b2)
        B = np.array([b1, b2], float).T
        E = np.array([e1, e2], float)              # 2x3
        self.B = B
        self.A = np.linalg.solve(B, E)             # 2x3


CT = 0.5 * math.sqrt(7.0 / 3.0)     # 0.7637626158; see the header. mu_p <= CT/lambda_1


_OFFS1 = np.array([(i, j) for i in range(-1, 2) for j in range(-1, 2)], float)
_OFFS2 = np.array([(i, j) for i in range(-2, 3) for j in range(-2, 3)], float)


def _nint(a, b):
    """Nearest integer to a/b (b > 0), in exact integer arithmetic."""
    q, rr = divmod(a, b)
    return q + 1 if 2 * rr >= b else q


def gauss_reduce_int(u, v):
    """Lagrange-Gauss reduction of an integer rank-2 basis, exactly.

    Needed because `kernel_basis` returns the raw e_i - n_i z0 construction, which can be
    wildly skew (sin(angle) down to 0.007 at |n| ~ 12).  After reduction sin(angle) >=
    sqrt3/2, which is what makes a modest enumeration range provably sufficient --
    our internal notes
    """
    u, v = list(u), list(v)
    for _ in range(1000):
        nu = u[0] ** 2 + u[1] ** 2 + u[2] ** 2
        nv = v[0] ** 2 + v[1] ** 2 + v[2] ** 2
        if nu > nv:
            u, v, nu, nv = v, u, nv, nu
        if nu == 0:
            break
        q = _nint(u[0] * v[0] + u[1] * v[1] + u[2] * v[2], nu)
        if q == 0:
            break
        v = [v[i] - q * u[i] for i in range(3)]
        if v[0] ** 2 + v[1] ** 2 + v[2] ** 2 >= nu:
            break
    return tuple(u), tuple(v)


def kernel_basis_exact(n):
    """A true Z-BASIS of Z^3 cap n^perp for primitive n.  Covolume exactly |n|.

    `horizon3d_v2.kernel_basis` picks the first independent pair out of the generating triple
    {e_i - n_i z0}.  A generating triple of a rank-2 lattice need not contain a basis pair, and
    it does not: for 580 of the 2965 primitive n with |n| <= 12 (19.6%) it returns a strict
    SUBLATTICE, of index up to 6.  The identical mistake was already found and fixed once in
    `kernel_basis_for_projection` -- see its docstring -- but never in `kernel_basis`.

    Consequence when used to enumerate directions: p = a*u + b*v then ranges only over that
    sublattice, so those planes lose up to 83% of their primitive p regardless of the range R,
    and Gauss-reducing a sublattice basis still leaves a sublattice.

    Correct construction: take M in GL3(Z) with first ROW n (exists iff n is primitive), so
    <n,x> = (M x)_1; then the kernel is M^{-1}({0} x Z^2), i.e. columns 2 and 3 of M^{-1},
    which is integral because det M = +-1.
    """
    from horizon3d import complete_to_unimodular
    U = complete_to_unimodular(tuple(int(x) for x in n))     # first COLUMN is n
    M = [[U[j][i] for j in range(3)] for i in range(3)]       # transpose: first ROW is n
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
           - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    assert det in (1, -1), f"not unimodular: det={det} for n={n}"
    # Minv = adj(M)/det, integral; cofactor C_ij, and (adj)_ij = C_ji
    def cof(i, j):
        r = [k for k in range(3) if k != i]
        c = [k for k in range(3) if k != j]
        m = M[r[0]][c[0]] * M[r[1]][c[1]] - M[r[0]][c[1]] * M[r[1]][c[0]]
        return m if (i + j) % 2 == 0 else -m
    Minv = [[cof(j, i) * det for j in range(3)] for i in range(3)]
    u = tuple(Minv[i][1] for i in range(3))
    v = tuple(Minv[i][2] for i in range(3))
    assert dot(u, n) == 0 and dot(v, n) == 0, (n, u, v)
    return gauss_reduce_int(u, v)


def lambda1_kernel(p):
    """lambda_1(Z^3 cap p^perp), exactly, from p alone.

    Must NOT be inferred from which normals a cap-based enumeration happened to pair with p:
    p is paired with n only when |p| <= |n|/(2r), so it never meets its own shortest normal
    once 2r|p| > lambda_1, and the recorded value is then too big -- which makes the (T)
    bound 1/lambda_1 too small, i.e. not a bound at all (review-aprime.md Finding 1).
    """
    u, v = kernel_basis_exact(p)
    return math.sqrt(min(dot(u, u), dot(v, v)))


def _covrad_pre(C, d, tiles=1, rguess=None):
    """Exact covering radius of pi_p(C + Z^3), using precomputed projection data.

    `rguess` trims the 3x3 tiling to the points that can possibly matter: a Delaunay
    circumcentre lying in the central cell with circumradius R is determined only by points
    within distance R of that cell, so keeping the points within `rguess` of the cell is
    exact PROVIDED the resulting maximum comes out <= rguess.  That is checked, and the full
    tiling is recomputed if it fails -- the trim can never silently under-report.
    """
    B = d.B
    Tc = C @ d.A.T
    Tc = Tc - np.floor(Tc)
    offs = _OFFS1 if tiles == 1 else _OFFS2
    pts_l = (Tc[:, None, :] + offs[None, :, :]).reshape(-1, 2)
    if tiles == 1:
        # Start from THIS direction's own length scale -- sqrt(cell area / m) -- not from a
        # global radius, which for large |p| exceeds the whole cell and trims nothing.
        # Escalate until the self-check passes; each retry is cheap next to the full set.
        est = rguess if rguess is not None else \
            1.5 * math.sqrt(abs(float(np.linalg.det(B))) / max(len(C), 1))
        gap = pts_l - np.clip(pts_l, 0.0, 1.0)      # displacement to the central cell
        dist = np.linalg.norm(gap @ B.T, axis=1)
        for _ in range(5):
            keep = dist <= est
            nk = int(keep.sum())
            if nk >= len(pts_l):
                break
            if nk >= 4:
                try:
                    r = _circum_max(pts_l[keep] @ B.T, B)
                except Exception:
                    break
                if r <= est:
                    return r
            est *= 2.0
    return _circum_max(pts_l @ B.T, B)


def _circum_max(pts, B):
    """Largest Delaunay circumradius whose circumcentre lies in the central cell of B."""
    tri = Delaunay(pts)
    a = pts[tri.simplices[:, 0]]
    b = pts[tri.simplices[:, 1]]
    c = pts[tri.simplices[:, 2]]
    det = 2 * (a[:, 0] * (b[:, 1] - c[:, 1]) + b[:, 0] * (c[:, 1] - a[:, 1])
               + c[:, 0] * (a[:, 1] - b[:, 1]))
    ok = np.abs(det) > 1e-14
    na, nb, nc = (a ** 2).sum(1), (b ** 2).sum(1), (c ** 2).sum(1)
    ux = na * (b[:, 1] - c[:, 1]) + nb * (c[:, 1] - a[:, 1]) + nc * (a[:, 1] - b[:, 1])
    uy = na * (c[:, 0] - b[:, 0]) + nb * (a[:, 0] - c[:, 0]) + nc * (b[:, 0] - a[:, 0])
    with np.errstate(invalid="ignore", divide="ignore"):
        cen = np.stack([ux / det, uy / det], 1)
    cl = np.linalg.solve(B, cen.T).T
    inside = ok & (cl[:, 0] >= -1e-9) & (cl[:, 0] < 1 + 1e-9) \
                & (cl[:, 1] >= -1e-9) & (cl[:, 1] < 1 + 1e-9)
    if not inside.any():
        return float("inf")
    return float(np.linalg.norm(cen[inside] - a[inside], axis=1).max())


# ---------------------------------------------------------------- the direction set

class DirectionSet:
    """Generic Theorem A' direction set for d=3: no lattice-rule structure assumed.

    Built for a reference radius `r`:
      * hyperplanes: every primitive n with |n| <= hcap  (A': hcap = 1/r);
      * lines: for each such n, every primitive p ⊥ n with
        |p| <= (|n|/2)/sqrt(r^2-(G_n/2)^2), the cap that (G) actually licenses.  There is no
        finite C-free cap: it diverges as G_n -> 2r.  Pass C=... or gmax=...

    `nkeep` short normals are remembered per direction; the (G) bound is minimised over
    them.  Keeping more prunes harder but costs memory.
    """

    # Empirical cost law, fitted on this box over hcap 8..18 (our internal notes):
    #   #dirs ~= 0.51 * hcap^5,  at 0.56 kB per direction.
    # The fit reproduces the logged #dirs=381003 of the m=80 run (hcap 14.9) to 0.5%.
    # It is used only to refuse an allocation that would OOM the box, never to skip work.
    DIRS_PER_HCAP5 = 0.51
    KB_PER_DIR = 0.56
    BUDGET_MB = 1200.0

    @classmethod
    def predict(cls, hcap):
        """(predicted #dirs, predicted MB) for a given hyperplane cap."""
        n = cls.DIRS_PER_HCAP5 * hcap ** 5
        return n, n * cls.KB_PER_DIR / 1024.0

    def __init__(self, r, hcap=None, pcap=None, nkeep=4, verbose=False, budget_mb=None,
                 C=None, gmax=None, allow_unsound_gzero=False):
        """r: reference radius (largest ball).  Exactly one of C / gmax / allow_unsound_gzero.

        The |p| cap depends on the configuration through G_n, and there is NO finite C-free
        cap (review-aprime.md Finding 3): cap(G_n) = (|n|/2)/sqrt(r^2-(G_n/2)^2) increases
        with G_n and diverges as G_n -> 2r.  So one of:

          C=...      per-n exact caps from the actual gaps.  Correct and tightest; the set is
                     then valid for THIS C only, and `check(C2)` must pass for any other.
          gmax=...   a uniform assumed bound on max_n G_n, verified later by `check`.
          allow_unsound_gzero=True   reproduce the historical G_n = 0 caps.  NOT A' complete;
                     kept only to regenerate pre-2026-07-30 numbers.
        """
        self.r = r
        self.hcap = hcap if hcap is not None else CT / r
        self.pcap = pcap
        if (C is None) and (gmax is None) and not allow_unsound_gzero:
            raise ValueError(
                "DirectionSet needs C=... (exact per-n caps) or gmax=... (assumed bound on "
                "max_n G_n, checked later). Passing neither used to silently build a set "
                "that is not A'-complete -- see our internal notes Use "
                "allow_unsound_gzero=True only to reproduce historical numbers.")
        t0 = time.time()
        self.N = primitive_vecs(self.hcap)
        self.Narr = np.array(self.N, float)
        self.Nnorm = np.linalg.norm(self.Narr, axis=1)

        # --- per-n gap used to set the cap
        if C is not None:
            self.Gassumed = self.gaps(np.asarray(C, float) % 1.0)
        elif gmax is not None:
            self.Gassumed = np.full(len(self.N), float(gmax))
        else:
            self.Gassumed = np.zeros(len(self.N))
        bad = np.nonzero(self.Gassumed >= 2 * r - 1e-15)[0]
        if len(bad):
            i = int(bad[np.argmax(self.Gassumed[bad])])
            raise ValueError(
                f"G_n = {self.Gassumed[i]:.6f} >= 2r = {2*r:.6f} for n={self.N[i]}: the "
                f"n-heights have a gap wider than a ball, i.e. a slab of thickness 2r with no "
                f"centre in it, i.e. a FREE LINE (lowerbound.py bound B2). No finite |p| cap "
                f"exists and the configuration is infeasible; nothing to enumerate.")
        capf = (self.Nnorm / 2) / np.sqrt(r * r - (self.Gassumed / 2) ** 2)
        if pcap is not None:
            capf = np.minimum(capf, pcap)

        budget = self.BUDGET_MB if budget_mb is None else budget_mb
        if budget and pcap is None:
            # cap grew by this factor over the historical G_n = 0 sizing; #dirs ~ cap^2
            infl = float(np.mean((capf / (self.Nnorm / (2 * r))) ** 2))
            nd, mb = self.predict(self.hcap)
            nd, mb = nd * infl, mb * infl
            if mb > budget:
                raise MemoryError(
                    f"DirectionSet(r={r:.5g}) => hcap={self.hcap:.1f}, predicted "
                    f"{nd:.3g} directions / {mb:.0f} MB > budget {budget:.0f} MB "
                    f"(cap inflation from G_n: x{infl:.2f}). Cost is O(hcap^5) = "
                    f"O(dmin^-5): floor the reference radius (see optimise3d.dmin_floor) "
                    f"or raise budget_mb deliberately.")

        dirs = {}                                   # canonical p -> _Dir
        for ni, n in enumerate(self.N):
            cap = float(capf[ni])
            cap2 = cap * cap * (1 + 1e-12)          # bias the boundary INTO the set (F5)
            # Gauss-reduce: the raw kernel basis can have sin(angle) ~ 0.007, and then no
            # modest enumeration range reaches every p (Finding 2).
            u, v = kernel_basis_exact(n)
            lu = math.sqrt(dot(u, u))
            lv = math.sqrt(dot(v, v))
            cr = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2],
                  u[0] * v[1] - u[1] * v[0])
            area = math.sqrt(dot(cr, cr))
            # |a| <= cap |v| / area and |b| <= cap |u| / area, from the dual basis: this is
            # the correct range for ANY basis.  min(lu,lv) is not (that was the bug).
            R = int(math.ceil(cap * max(lu, lv) / area)) + 1
            for a in range(-R, R + 1):
                for b in range(-R, R + 1):
                    p = (a * u[0] + b * v[0], a * u[1] + b * v[1], a * u[2] + b * v[2])
                    if p == (0, 0, 0) or igcd(*p) != 1:
                        continue
                    if dot(p, p) > cap2:
                        continue
                    q = p if p > (-p[0], -p[1], -p[2]) else (-p[0], -p[1], -p[2])
                    d = dirs.get(q)
                    if d is None:
                        d = dirs[q] = _Dir(q)
                    if len(d.ns) < nkeep:
                        d.ns.append(ni)
            if verbose and ni % 200 == 0:
                print(f"    n {ni}/{len(self.N)}  dirs so far {len(dirs)}", flush=True)

        self.dirs = list(dirs.values())
        for d in self.dirs:
            d.ns.sort(key=lambda i: self.Nnorm[i])
            # lambda_1 from p itself, NOT from the normals the cap happened to pair with it
            d.lam1 = lambda1_kernel(d.p)
        self.pnorm = np.array([d.pn for d in self.dirs])
        self.lam1 = np.array([d.lam1 for d in self.dirs])
        # ragged (ndirs, nkeep) index table, padded with the direction's own first normal
        self.nidx = np.array([(d.ns + [d.ns[0]] * nkeep)[:nkeep] for d in self.dirs])
        self.build_time = time.time() - t0

    def __len__(self):
        return len(self.dirs)

    def check(self, C):
        """Raise unless this set is A'-complete for C: every actual G_n <= the assumed one.

        The caps were built from `Gassumed`.  If the real configuration has a wider gap in
        some n-height, directions beyond the cap were never built and the maximum over this
        set is not the maximum over A'.  Called by `_branch_and_bound`, so a set reused
        across a changing C cannot silently go stale.
        """
        G = self.gaps(np.asarray(C, float) % 1.0)
        over = np.nonzero(G > self.Gassumed + 1e-12)[0]
        if len(over):
            i = int(over[np.argmax(G[over] - self.Gassumed[over])])
            raise ValueError(
                f"direction set is not A'-complete for this C: n={self.N[i]} has "
                f"G_n={G[i]:.6f} > assumed {self.Gassumed[i]:.6f}, so its |p| cap "
                f"{ (self.Nnorm[i]/2)/math.sqrt(max(self.r**2-(self.Gassumed[i]/2)**2,1e-300)):.3f} "
                f"is too small. Rebuild with C=this or a larger gmax.")

    def gaps(self, C):
        """G_n = maxgap{<c,n> mod 1} / |n|, for every n, vectorised."""
        V = C @ self.Narr.T
        V -= np.floor(V)
        V.sort(axis=0)
        g = np.diff(V, axis=0).max(axis=0) if V.shape[0] > 1 else np.ones(V.shape[1])
        wrap = V[0] + 1.0 - V[-1]
        return np.maximum(g, wrap) / self.Nnorm


def torus_dmin_fast(C):
    """Min torus distance between DISTINCT centres; 0.0 if two coincide.

    Vectorised twin of horizon3d_v2.torus_dmin.  Same contract: NO magnitude filter (that
    once hid 53 superimposed sphere pairs), distinctness is handled by masking i == j only.
    """
    m = len(C)
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)                       # nearest torus representative
    d2 = (D ** 2).sum(-1)
    d2[np.arange(m), np.arange(m)] = np.inf
    return math.sqrt(float(d2.min()))


# ---------------------------------------------------------------- the evaluator

def _branch_and_bound(C, ds, tiles=1, budget=None):
    """Returns (best mu, arg direction, dmin, [(mu, _Dir) evaluated])."""
    dm = torus_dmin_fast(C)
    if dm <= 0.0:
        return float("inf"), None, 0.0, []
    ds.check(C)                                         # A'-completeness for THIS C
    G = ds.gaps(C)

    # upper bound per direction: min over remembered normals of the (G) bound, and (T)
    Gn = G[ds.nidx]                                     # (ndirs, nkeep)
    Nn = ds.Nnorm[ds.nidx]
    ub = np.sqrt((Gn / 2) ** 2 + (Nn / (2 * ds.pnorm[:, None])) ** 2).min(axis=1)
    np.minimum(ub, CT / ds.lam1, out=ub)

    order = np.argsort(-ub)
    best, arg, active, nev = 0.0, None, [], 0
    for i in order:
        if ub[i] <= best:
            break
        d = ds.dirs[i]
        d.build_projection()
        mu = _covrad_pre(C, d, tiles)
        nev += 1
        active.append((mu, d))
        if mu > best:
            best, arg = mu, d
        if budget is not None and nev >= budget:
            break
    active.sort(key=lambda t: -t[0])
    return best, arg, dm, active


def fast_ratio(C, ds, tiles=1, return_active=False, budget=None):
    """RATIO = max_p mu_p / (dmin/2) over the generic A' set `ds`.  Feasible iff < 1.

    Branch and bound: directions are visited in decreasing order of an upper bound on mu_p,
    and the exact (Delaunay) covering radius is computed only while that bound still exceeds
    the best exact value found so far.  Both bounds are genuine upper bounds, so the result
    is the true maximum over `ds` -- verified against brute force in __main__.
    """
    C = np.ascontiguousarray(np.asarray(C, float) % 1.0)
    best, arg, dm, active = _branch_and_bound(C, ds, tiles, budget)
    if dm <= 0.0:
        return (float("inf"), None, 0.0, []) if return_active else (float("inf"), None, 0.0)
    rt = best / (dm / 2)
    p = arg.p if arg is not None else None
    if return_active:
        return rt, p, dm, [(mu, d.p) for mu, d in active]
    return rt, p, dm


class ActiveSet:
    """The worst `k` directions, frozen, for use as an optimiser inner loop.

    `value` is a LOWER bound on the true RATIO (it maximises over a subset), so it can be
    driven down while the true RATIO stays put -- `refresh` re-runs the full branch and
    bound and must be called periodically, and the accept/report number must always be
    `fast_ratio`, never this.  Per trap 2 in PLAN-next.md, a surrogate that has not been
    checked against the real measurement is worthless.
    """

    def __init__(self, ds, C, k=256, tiles=1):
        self.ds, self.k, self.tiles = ds, k, tiles
        self.refresh(C)

    def refresh(self, C):
        C = np.ascontiguousarray(np.asarray(C, float) % 1.0)
        best, arg, dm, active = _branch_and_bound(C, self.ds, self.tiles)
        self.dirs = [d for _, d in active[:self.k]]
        self.full_ratio = best / (dm / 2) if dm > 0 else float("inf")
        return self.full_ratio

    def value(self, C):
        """(RATIO restricted to the active set, worst p).  Lower bound on the true RATIO."""
        C = np.ascontiguousarray(np.asarray(C, float) % 1.0)
        dm = torus_dmin_fast(C)
        if dm <= 0.0:
            return float("inf"), None
        best, arg = 0.0, None
        for d in self.dirs:
            mu = _covrad_pre(C, d, self.tiles)
            if mu > best:
                best, arg = mu, d.p
        return best / (dm / 2), arg


def hyper_ratio(C, ds):
    """max_n G_n/2 over (dmin/2): the hyperplane condition (H), same normalisation."""
    C = np.asarray(C, float) % 1.0
    dm = torus_dmin_fast(C)
    if dm <= 0.0:
        return float("inf")
    return float(ds.gaps(C).max() / 2) / (dm / 2)


if __name__ == "__main__":
    from search3d_v3 import build, mu_dir
    from shift_opt import optimise_shifts

    def cand(M, k1, k2):
        s, _, _ = optimise_shifts(M, k1, k2, 2, tries=20000, refine=4000, seed=11)
        return np.array(build(M, k1, k2, s))

    print("1. per-direction mu vs search3d_v3.mu_dir (independent projection code)")
    C = cand(43, 26, 31)
    ds = DirectionSet(torus_dmin_fast(C) / 2, C=C)
    rng = np.random.default_rng(5)
    w = 0.0
    for i in rng.integers(0, len(ds), 400):
        d = ds.dirs[i]
        d.build_projection()
        w = max(w, abs(_covrad_pre(C, d) - mu_dir(C, d.p, tiles=1)))
    print(f"   max disagreement over 400 directions: {w:.3e}")

    print("2. torus_dmin_fast vs horizon3d_v2.torus_dmin, incl. coincident centres")
    from horizon3d_v2 import torus_dmin
    w = max(abs(torus_dmin_fast(np.array(X)) - torus_dmin([tuple(x) for x in X]))
            for X in (rng.random((30, 3)) for _ in range(5)))
    dup = torus_dmin_fast(np.array([(0.1, 0.2, 0.3), (0.1, 0.2, 0.3), (0.5, 0.5, 0.5)]))
    print(f"   max disagreement: {w:.3e}   coincident centres -> {dup} (must be 0.0)")

    print("3. branch and bound vs brute force over the whole direction set")
    bb, _, dm, _ = _branch_and_bound(C, ds)
    brute = 0.0
    for d in ds.dirs:
        d.build_projection()
        brute = max(brute, _covrad_pre(C, d))
    print(f"   B&B {bb/(dm/2):.6f}  brute {brute/(dm/2):.6f}  over {len(ds)} directions  "
          f"agree={abs(bb-brute) < 1e-9}")

    print("4. published RATIOs (result-d3-family-refuted.md) on the GENERIC direction set")
    for (M, k1, k2, want) in [(43, 26, 31, 1.3310), (37, 4, 26, 1.3649),
                              (53, 18, 31, 1.4235), (61, 46, 50, 1.6024)]:
        C = cand(M, k1, k2)
        ds = DirectionSet(torus_dmin_fast(C) / 2, C=C)
        t = time.time()
        rt, arg, dmin, act = fast_ratio(C, ds, return_active=True)
        print(f"   M={M:3d} ({k1:2d},{k2:2d}): RATIO={rt:.4f} published={want} "
              f"{'OK' if abs(rt-want) < 5e-4 else 'MISMATCH'}  worst={arg}  "
              f"{len(act)}/{len(ds)} dirs  {time.time()-t:.2f}s", flush=True)

    print("5. ActiveSet inner-loop cost")
    C = cand(43, 26, 31)
    ds = DirectionSet(torus_dmin_fast(C) / 2, C=C)
    for k in (64, 256):
        a = ActiveSet(ds, C, k=k)
        t = time.time()
        for _ in range(10):
            v, _ = a.value(C)
        print(f"   k={k:4d}: active RATIO={v:.4f} (full {a.full_ratio:.4f})  "
              f"{(time.time()-t)/10*1e3:.0f} ms/eval")
