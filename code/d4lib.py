"""Shared machinery for the d=4 finite-horizon construction.

Balls: centres C (n x d, in [0,1)^d) and radii rad (n,), on T^d = R^d / Z^d.

subspace_hole(C, rad, vecs): vecs is a list of k integer vectors forming a basis of V ∩ Z^d for a rational
k-dimensional subspace V.  Some translate x+V misses every ball iff hole > 0, where
    hole = max_y min_i ( dist(y, pi(c_i + Z^d)) - r_i ),   pi = orthogonal projection onto V^perp.
k=1: lines in a direction p.  k=2: planes, the limits of direction families inside them.
Grid plus compass refinement: a positive value comes with a witness x in R^d (check it with
verify_free, which uses no lattice basis at all); a negative value is only a screen.

hyperplane_hole(C, rad, w): the k=d-1 case, computed exactly (max of a min of tents).
"""
import itertools
import math

import numpy as np

# ---------------------------------------------------------------- configurations

def half_vectors(d, parity):
    return [v for v in itertools.product((0.0, 0.5), repeat=d) if sum(1 for x in v if x) % 2 == parity]


def s1_holes(R=0.353, s=0.146):
    """D4/2 at R plus its three deep-hole cosets at s: 32 balls, rational (denominator 4)."""
    D4h = half_vectors(4, 0)
    odd = half_vectors(4, 1)
    q1 = [tuple((x + .25) % 1 for x in v) for v in D4h]
    q2 = [tuple((x + y) % 1 for x, y in zip(v, (.25, .25, .25, .75))) for v in D4h]
    return np.array(D4h + odd + q1 + q2, float), np.array([R] * 8 + [s] * 24, float)


def s1_only(R=0.353):
    return np.array(half_vectors(4, 0), float), np.array([R] * 8, float)


# ---------------------------------------------------------------- symmetry (signed permutations)

def signed_perms(d=4):
    G = []
    for perm in itertools.permutations(range(d)):
        P = np.eye(d)[list(perm)]
        for sg in itertools.product((1, -1), repeat=d):
            G.append(np.diag(sg) @ P)
    return np.array(G)


G4 = signed_perms(4)


def _keys(pts, rad=None, den=10**6):
    k = np.rint((pts % 1.0) * den).astype(np.int64) % den
    if rad is not None:
        k = np.hstack([k, np.rint(np.asarray(rad) * den).astype(np.int64)[:, None]])
    return k


def orbit_mod1(z, G=G4):
    pts = (G @ np.asarray(z, float)) % 1.0
    _, idx = np.unique(_keys(pts), axis=0, return_index=True)
    return pts[np.sort(idx)]


def is_invariant(C, rad, G=G4):
    base = {tuple(r) for r in _keys(C, rad)}
    for g in G:
        if {tuple(r) for r in _keys(C @ g.T, rad)} != base:
            return False
    return True


def primitive_orbits(d, maxn2, minn2=1):
    R = math.isqrt(maxn2)
    out = set()
    for v in itertools.product(range(0, R + 1), repeat=d):
        n2 = sum(x * x for x in v)
        if minn2 <= n2 <= maxn2 and math.gcd(*v) == 1:
            out.add(tuple(sorted(v)))
    return sorted(out, key=lambda v: (sum(x * x for x in v), v))


# ---------------------------------------------------------------- packing

def min_gap_brute(C, rad):
    diff = C[:, None, :] - C[None, :, :]
    diff -= np.rint(diff)
    gap = np.linalg.norm(diff, axis=2) - rad[:, None] - rad[None, :]
    np.fill_diagonal(gap, np.inf)          # coincident distinct centres still give -r_i-r_j < 0
    return min(gap.min(), 1 - 2 * rad.max())


def clearance_many_brute(Z, C, rad):
    out = np.empty(len(Z))
    for s in range(0, len(Z), 512):
        diff = Z[s:s + 512, None, :] - C[None, :, :]
        diff -= np.rint(diff)
        out[s:s + 512] = (np.linalg.norm(diff, axis=2) - rad[None, :]).min(1)
    return out


def _in_box(X):
    X = np.mod(X, 1.0)
    X[X >= 1.0] = 0.0
    return X


def _class_trees(C, rad):
    from scipy.spatial import cKDTree
    Cb = _in_box(np.asarray(C, float))
    return [(r, Cb[rad == r], cKDTree(Cb[rad == r], boxsize=1.0)) for r in np.unique(rad)]


def min_gap(C, rad):
    """Exact, via one periodic k-d tree per radius class: the nearest neighbour of class b to each point of
    class a gives the minimum a-b distance, hence the minimum gap for that pair of radii. Tick 3 replaced
    the all-pairs version, whose n x n x 4 array reached 1.75 GB at 7392 balls on a 7 GB machine."""
    trees = _class_trees(C, rad)
    best = 1 - 2 * rad.max()
    for ia, (ra, Pa, _) in enumerate(trees):
        for rb, Pb, tb in trees[ia:]:
            same = ra == rb
            if same and len(Pb) < 2:
                continue
            d, _ = tb.query(Pa, k=2 if same else 1)
            d = d[:, 1] if same else d
            best = min(best, d.min() - ra - rb)
    return best


def clearance_many(Z, C, rad):
    """Exact min_i (|z - c_i| - r_i) over the torus, one periodic k-d tree per radius class."""
    Zb = _in_box(np.asarray(Z, float))
    out = np.full(len(Zb), np.inf)
    for r, _, t in _class_trees(C, rad):
        out = np.minimum(out, t.query(Zb)[0] - r)
    return out


# ---------------------------------------------------------------- lattices

def unimodular_completion(vecs):
    """Integer unimodular U (d x d) whose first k columns span the lattice spanned by vecs.
    Raises unless vecs is a basis of a saturated sublattice."""
    k, d = len(vecs), len(vecs[0])
    R = [[int(vecs[j][i]) for j in range(k)] for i in range(d)]
    Minv = [[int(i == j) for j in range(d)] for i in range(d)]
    row = 0
    for col in range(k):
        while True:
            nz = [i for i in range(row, d) if R[i][col] != 0]
            if not nz:
                raise ValueError("dependent vectors")
            piv = min(nz, key=lambda i: abs(R[i][col]))
            others = [i for i in nz if i != piv]
            if not others:
                break
            for i in others:
                q = R[i][col] // R[piv][col]
                R[i] = [a - q * b for a, b in zip(R[i], R[piv])]
                for r_ in range(d):
                    Minv[r_][piv] += q * Minv[r_][i]
        if piv != row:
            R[row], R[piv] = R[piv], R[row]
            for r_ in range(d):
                Minv[r_][row], Minv[r_][piv] = Minv[r_][piv], Minv[r_][row]
        row += 1
    if abs(math.prod(R[i][i] for i in range(k))) != 1:
        raise ValueError("not a basis of a saturated sublattice")
    U = np.array(Minv, dtype=np.int64)
    A = np.array(vecs, dtype=np.int64).T
    T = np.array([R[i] for i in range(k)], dtype=np.int64)
    assert np.array_equal(U[:, :k] @ T, A)
    assert abs(round(np.linalg.det(U.astype(float)))) == 1
    return U


def lll(B, delta=0.99):
    B = B.copy()
    n = B.shape[1]

    def gs(B):
        Bs = np.zeros_like(B)
        mu = np.zeros((n, n))
        for i in range(n):
            v = B[:, i].copy()
            for j in range(i):
                mu[i, j] = B[:, i] @ Bs[:, j] / (Bs[:, j] @ Bs[:, j])
                v -= mu[i, j] * Bs[:, j]
            Bs[:, i] = v
        return Bs, mu

    Bs, mu = gs(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k, j])
            if q:
                B[:, k] -= q * B[:, j]
                Bs, mu = gs(B)
        if Bs[:, k] @ Bs[:, k] >= (delta - mu[k, k - 1] ** 2) * (Bs[:, k - 1] @ Bs[:, k - 1]):
            k += 1
        else:
            B[:, [k, k - 1]] = B[:, [k - 1, k]]
            Bs, mu = gs(B)
            k = max(k - 1, 1)
    return B


def perp_basis(vecs):
    A = np.array(vecs, float)                 # k x d
    k = A.shape[0]
    return np.linalg.svd(A)[2][k:].T          # d x m orthonormal basis of V^perp


def projector(vecs):
    k = len(vecs)
    U = unimodular_completion(vecs)
    Q = perp_basis(vecs)
    B = lll(Q.T @ U[:, k:].astype(float))
    return Q, B


# ---------------------------------------------------------------- holes

def subspace_hole(C, rad, vecs, grid=None, K=None, starts=16, method="tree"):
    """method="tree": one k-d tree per radius class, f(y) = min_class (nearest distance - r_class), which is
    exactly the brute-force minimum; method="brute": the tick-1 all-pairs evaluation, kept for checking."""
    Q, B = projector(vecs)
    m = B.shape[0]
    grid = grid or {1: 600, 2: 90, 3: 22}[m]
    K = K or {1: 4, 2: 3, 3: 2}[m]
    Binv = np.linalg.inv(B)
    Z = C @ Q
    Z = ((Z @ Binv.T) % 1.0) @ B.T
    ks = np.array(list(itertools.product(range(-K, K + 1), repeat=m)), float)
    P = (Z[:, None, :] + (ks @ B.T)[None]).reshape(-1, m)
    Rl = np.repeat(rad, len(ks))
    corners = np.array(list(itertools.product((0, 1), repeat=m)), float) @ B.T
    lo, hi = corners.min(0) - 2 * rad.max() - 1e-9, corners.max(0) + 2 * rad.max() + 1e-9
    keep = np.all((P > lo) & (P < hi), axis=1)
    P, Rl = P[keep], Rl[keep]
    chunk = max(1, int(3e6 // max(1, len(P))))

    if method == "tree":
        from scipy.spatial import cKDTree
        classes = [(r, cKDTree(P[Rl == r])) for r in np.unique(Rl)]

        def f(Y):
            out = np.full(len(Y), np.inf)
            for r, tree in classes:
                out = np.minimum(out, tree.query(Y)[0] - r)
            return out
    else:
        def f(Y):
            out = np.empty(len(Y))
            for s in range(0, len(Y), chunk):
                D = np.linalg.norm(Y[s:s + chunk, None, :] - P[None, :, :], axis=2) - Rl[None, :]
                out[s:s + chunk] = D.min(1)
            return out

    g = (np.arange(grid) + 0.5) / grid
    Y = np.array(list(itertools.product(g, repeat=m))) @ B.T
    F = f(Y)
    order = np.argsort(F)[-starts:]
    step = np.linalg.norm(B, axis=0).max() / grid
    moves = [np.eye(m), -np.eye(m)]
    if m > 1:
        moves.append(np.array(list(itertools.product((-1, 1), repeat=m))) / math.sqrt(m))
    moves = np.vstack(moves)
    best, ybest = -np.inf, None
    for idx in order:
        y, fy, s = Y[idx], F[idx], step
        while s > 1e-8:
            cand = y + s * moves
            fc = f(cand)
            j = fc.argmax()
            if fc[j] > fy:
                y, fy = cand[j], fc[j]
            else:
                s /= 2
        if fy > best:
            best, ybest = fy, y
    return best, Q @ ybest


def verify_free(C, rad, vecs, x):
    """min over balls and ALL relevant lifts of (distance from centre to x+V) - r, in R^d directly."""
    V = np.array(vecs, float)
    Q = perp_basis(vecs)
    x = np.asarray(x, float) % 1.0
    box = int(math.ceil(np.linalg.norm(V, axis=1).sum())) + 3
    d = C.shape[1]
    rest = np.array(list(itertools.product(range(-box, box + 1), repeat=d - 1)), float)
    best = np.inf
    W0 = C - x
    for k0 in range(-box, box + 1):
        K = np.hstack([np.full((len(rest), 1), k0), rest])
        for i in range(len(C)):
            perp = (W0[i] + K) @ Q
            best = min(best, np.linalg.norm(perp, axis=1).min() - rad[i])
    return best


def hyperplane_hole(C, rad, w, iters=60):
    """max over s in R/Z of min_i (circ(s, <w,c_i>)/|w| - r_i), in O(n log n) per step.

    f(s) >= v  iff  s lies outside every arc of half-width (r_i + v)|w| about t_i. So the maximum is the
    supremum of v for which those arcs fail to cover the circle, found by bisection on v with a sorted
    arc union. Tick 3 replaced the all-pairs version (hyperplane_hole_brute), whose n x n meshgrids need
    ~5 GB at 9000 balls."""
    w = np.asarray(w, float)
    nw = np.linalg.norm(w)
    t = (C @ w) % 1.0

    def covered(v):
        half = (rad + v) * nw
        if (half >= 0.5).any():
            return True
        live = half > 0
        if not live.any():
            return False
        a0, b0 = t[live] - half[live], t[live] + half[live]
        a = np.concatenate([a0 - 1.0, a0, a0 + 1.0])     # copies shifted by the period, so arcs that
        b = np.concatenate([b0 - 1.0, b0, b0 + 1.0])     # wrap across 0 or 1 cover [0, 1] directly
        order = np.argsort(a)
        a, b = a[order], b[order]
        cur = np.maximum.accumulate(np.concatenate([[0.0], b]))[:-1]   # reach before arc k, sweeping from 0
        if ((a > cur) & (cur < 1.0)).any():
            return False
        return b.max() >= 1.0

    lo, hi = -rad.max() - 1.0, 0.5 / nw + 1e-9
    for _ in range(iters):
        mid = (lo + hi) / 2
        if covered(mid):
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def hyperplane_hole_brute(C, rad, w):
    """Exact: max over s in R/Z of min_i (circ(s, <w,c_i>)/|w| - r_i)."""
    w = np.asarray(w, float)
    nw = np.linalg.norm(w)
    t = (C @ w) % 1.0
    half = rad * nw
    ti, tj = np.meshgrid(t, t, indexing="ij")
    hi_, hj = np.meshgrid(half, half, indexing="ij")
    cand = np.concatenate([((ti + tj + sh + hi_ - hj) / 2).ravel() for sh in (-1.0, 0.0, 1.0)]) % 1.0
    best = -np.inf
    for s in range(0, len(cand), 4096):
        dd = np.abs(cand[s:s + 4096, None] - t[None, :])
        dd = np.minimum(dd, 1 - dd)
        best = max(best, (dd / nw - rad[None, :]).min(1).max())
    return best


# ---------------------------------------------------------------- rational 2-planes

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def plucker(a, b):
    return np.stack([a[..., i] * b[..., j] - a[..., j] * b[..., i] for i, j in PAIRS], -1)


def _normalise(P):
    idx = np.argmax(P != 0, axis=-1)
    s = np.sign(np.take_along_axis(P, idx[..., None], -1))
    return P * s


def plane_orbits(maxh2):
    """Orbit representatives (under signed permutations) of ALL rational 2-planes in R^4 with height^2 <= maxh2.
    Returns list of (h2, a, b) with a, b a basis of H ∩ Z^4.

    Complete because every such plane has a Gauss-reduced basis with |a| <= |b| and
    |a|^2 |b|^2 <= (4/3) h^2 (Hermite, gamma_2 = 2/sqrt3), which is exactly the range enumerated.
    (Tick 1 found the first version capped |v|^2 <= 12 and so silently dropped planes like
    span(e1, (0,1,2,4)); see d4_check_planes.py.)"""
    hb = 4.0 * maxh2 / 3.0
    amax2 = math.floor(math.sqrt(hb))
    E = math.isqrt(int(hb))
    vs = [v for v in itertools.product(range(-E, E + 1), repeat=4)
          if 0 < sum(x * x for x in v) <= hb and v > tuple(-x for x in v)]
    V = np.array(vs, dtype=np.int64)
    n2 = (V ** 2).sum(1)
    Ps, As, Bs = [], [], []
    for ia in np.nonzero(n2 <= amax2)[0]:
        sel = (n2 >= n2[ia]) & (n2[ia] * n2 <= hb)
        Bc = V[sel]
        Ac = np.broadcast_to(V[ia], Bc.shape)
        P = plucker(Ac, Bc)
        h2 = (P ** 2).sum(1)
        g = np.gcd.reduce(np.abs(P), axis=1)
        ok = (h2 > 0) & (h2 <= maxh2) & (g == 1)
        Ps.append(_normalise(P[ok]))
        As.append(Ac[ok])
        Bs.append(Bc[ok])
    P, A, Bv = np.vstack(Ps), np.vstack(As), np.vstack(Bs)
    _, first = np.unique(P, axis=0, return_index=True)
    A, Bv = A[first], Bv[first]
    GA = np.einsum("gij,nj->ngi", G4.astype(np.int64), A)
    GB = np.einsum("gij,nj->ngi", G4.astype(np.int64), Bv)
    PG = _normalise(plucker(GA, GB))
    H = int(np.abs(PG).max()) + 1
    code = ((PG + H) * (2 * H + 1) ** np.arange(6)[::-1]).sum(-1)
    gbest = code.argmin(1)
    cbest = code[np.arange(len(code)), gbest]
    _, rep = np.unique(cbest, return_index=True)
    out = []
    for n in rep:
        a, b = GA[n, gbest[n]], GB[n, gbest[n]]
        out.append((int((plucker(a, b) ** 2).sum()), tuple(int(x) for x in a), tuple(int(x) for x in b)))
    return sorted(out)


# ---------------------------------------------------------------- full symmetry group of S1+holes (tick 3)

TRANS = np.array(half_vectors(4, 0), float)      # translations by D4/2; S1+holes is invariant under them


def full_orbit(z):
    """Orbit of z under signed permutations and D4/2 translations, mod 1."""
    pts = np.vstack([orbit_mod1(np.asarray(z, float) + t) for t in TRANS]) % 1.0
    _, idx = np.unique(_keys(pts), axis=0, return_index=True)
    return pts[np.sort(idx)]


def translation_invariant(C, rad):
    base = {tuple(r) for r in _keys(C, rad)}
    return all({tuple(r) for r in _keys(C + t, rad)} == base for t in TRANS)


def orbit_spacing(orb):
    """Minimum distance between distinct points of a point set on the torus (periodic k-d tree)."""
    if len(orb) < 2:
        return np.inf
    from scipy.spatial import cKDTree
    P = _in_box(np.asarray(orb, float))
    d, _ = cKDTree(P, boxsize=1.0).query(P, k=2)
    return d[:, 1].min()


def orbit_classes(C, rad):
    """Partition ball indices into full-group orbits; asserts each orbit has one radius."""
    keymap = {tuple(k): i for i, k in enumerate(_keys(C))}
    label = -np.ones(len(C), int)
    classes = []
    for i in range(len(C)):
        if label[i] >= 0:
            continue
        members = [keymap[tuple(k)] for k in _keys(full_orbit(C[i]))]
        assert len(set(np.round(rad[members], 12))) == 1, "orbit with mixed radii"
        label[members] = len(classes)
        classes.append(np.array(members))
    return classes


# ---------------------------------------------------------------- covering octree (tick 3)

def octree_cover(C, rad, p, maxdepth=16, max_boxes=4e7, keep=200):
    """Try to cover the projected cell of direction p by balls with a float octree.

    A box counts as covered if min_i(|centre - P_i| - r_i) + half-diagonal < 0, which is stricter than the
    exact corner test. Returns dict(status, leaves, boxes, depth, fmax, witnesses):
      status "certified": every box covered (a float covering certificate -- no search depth involved);
      status "open":      some box centre is itself uncovered (f > 0); witnesses are those points in R^4;
      status "unfinished": depth or box budget hit; witnesses are the worst remaining box centres.
    Adding balls can only turn a certified direction into a certified one."""
    import itertools as it
    from scipy.spatial import cKDTree
    SIGNS = np.array(list(it.product((-1, 1), repeat=3)), float)
    CHILD = np.array(list(it.product((0, 1), repeat=3)), float)
    Q, B = projector([p])
    Binv = np.linalg.inv(B)
    Z = ((C @ Q) @ Binv.T % 1.0) @ B.T
    ks = np.array(list(it.product(range(-2, 3), repeat=3)), float)
    P = (Z[:, None, :] + (ks @ B.T)[None]).reshape(-1, 3)
    Rl = np.repeat(rad, len(ks))
    trees = [(r, cKDTree(P[Rl == r])) for r in np.unique(Rl)]
    lo = np.zeros((1, 3))
    h, leaves, boxes = 1.0, 0, 0
    for depth in range(maxdepth + 1):
        centres = (lo + h / 2) @ B.T
        half = np.linalg.norm((SIGNS * (h / 2)) @ B.T, axis=1).max()
        f = np.full(len(lo), np.inf)
        for r, t in trees:
            f = np.minimum(f, t.query(centres)[0] - r)
        covered = f + half < 0
        leaves += int(covered.sum())
        boxes += len(lo)
        if (f > 0).any():
            idx = np.argsort(-f)[:keep]
            idx = idx[f[idx] > 0]
            return dict(status="open", leaves=leaves, boxes=boxes, depth=depth, fmax=float(f.max()),
                        witnesses=centres[idx] @ Q.T)
        rest = ~covered
        if not rest.any():
            return dict(status="certified", leaves=leaves, boxes=boxes, depth=depth, fmax=float(f.max()),
                        witnesses=np.zeros((0, 4)))
        if depth == maxdepth or rest.sum() * 8 > max_boxes:
            idx = np.nonzero(rest)[0]
            idx = idx[np.argsort(-f[idx])[:keep]]
            return dict(status="unfinished", leaves=leaves, boxes=boxes, depth=depth, fmax=float(f[rest].max()),
                        witnesses=centres[idx] @ Q.T)
        h /= 2
        lo = (lo[rest][:, None, :] + CHILD[None] * h).reshape(-1, 3)


def octree_measure(C, rad, p, depth=8, max_boxes=6e6):
    """Refine every not-yet-covered box down to a fixed depth, WITHOUT stopping at the first uncovered centre.
    Returns dict(n_uncovered, n_open, fmax, open_points (R^4 centres with f > 0), h) at that depth.
    n_open counts boxes whose centre is itself uncovered -- a monotone measure of how much of the cell is
    open, usable as a score where the maximum hole is not (tick 3: several hole components per orbit)."""
    import itertools as it
    from scipy.spatial import cKDTree
    SIGNS = np.array(list(it.product((-1, 1), repeat=3)), float)
    CHILD = np.array(list(it.product((0, 1), repeat=3)), float)
    Q, B = projector([p])
    Binv = np.linalg.inv(B)
    Z = ((C @ Q) @ Binv.T % 1.0) @ B.T
    ks = np.array(list(it.product(range(-2, 3), repeat=3)), float)
    P = (Z[:, None, :] + (ks @ B.T)[None]).reshape(-1, 3)
    Rl = np.repeat(rad, len(ks))
    trees = [(r, cKDTree(P[Rl == r])) for r in np.unique(Rl)]
    lo, h = np.zeros((1, 3)), 1.0
    for d in range(depth + 1):
        centres = (lo + h / 2) @ B.T
        half = np.linalg.norm((SIGNS * (h / 2)) @ B.T, axis=1).max()
        f = np.full(len(lo), np.inf)
        for r, t in trees:
            f = np.minimum(f, t.query(centres)[0] - r)
        rest = f + half >= 0
        if d == depth or not rest.any() or rest.sum() * 8 > max_boxes:
            op = f > 0
            return dict(n_uncovered=int(rest.sum()), n_open=int(op.sum()), fmax=float(f.max()) if len(f) else -1.0,
                        open_points=centres[op] @ Q.T, depth=d, h=h)
        h /= 2
        lo = (lo[rest][:, None, :] + CHILD[None] * h).reshape(-1, 3)
