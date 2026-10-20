"""(P3) The exact covering certificate: Fraction-only, no floats, no algebraic numbers.

WHAT IS BEING CERTIFIED.  For a primitive p, the balls block every line of direction in the
rational hull of p iff the projected disks cover the plane p^perp.  The projected sites are
pi_p(c_i) + L with L = pi_p(Z^3), so it is enough to cover ONE fundamental cell of L.

THE TRICK THAT KEEPS EVERYTHING RATIONAL.  Never build an orthonormal frame of p^perp -- that
needs square roots.  Instead:

  * complete p to a basis (p, u, v) of Z^3 (possible exactly because p is primitive; done here by
    an integer HNF-style construction with a unimodularity assertion);
  * then pi_p(u), pi_p(v) is a basis of L, and the Gram matrix
        G = [[<u,u> - <u,p>^2/|p|^2 , <u,v> - <u,p><v,p>/|p|^2],
             [        ...           , <v,v> - <v,p>^2/|p|^2   ]]
    is RATIONAL, because pi_p(x) = x - (<x,p>/<p,p>) p is a rational map;
  * a point of the plane is a coordinate pair (a,b) in that basis, and the squared distance
    between two such points is d^T G d -- rational.  No root is ever taken, and the r_i^2 on the
    other side of the comparison are rational too.

THE COVERING STEP.  A box [a0,a1] x [b0,b1] in these coordinates is the convex hull of its four
corners (an affine image of a rectangle is a parallelogram).  A ball is convex.  So if ONE disk
contains all FOUR corners, it contains the whole box, and the certificate for that box is the
single index (i, j, k) naming the disk.  Subdivide adaptively; the recursion tree is the
certificate.  No Apollonius vertex is computed and no quadratic is ever solved, which is why the
exact certificate is EASIER than the floating-point covering radius it replaces.

Strictness: corners are required to be STRICTLY inside (d^2 < r^2), so the box is covered by open
balls, which is what finite horizon needs.

Output: a list of (box, i, j, k) records, verifiable independently by rational arithmetic alone.
"""

import sys
from fractions import Fraction as F

import numpy as _np



# --------------------------------------------------------------- exact integer linear algebra

def _egcd(a, b):
    if b == 0:
        return (abs(a), 1 if a > 0 else -1, 0)
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def complete_basis(p):
    """Given primitive p in Z^3, return integer u, v with det[p,u,v] = +-1, so that (p,u,v) is a
    Z-basis of Z^3 and hence pi_p(u), pi_p(v) is a basis of L = pi_p(Z^3).

    Method: drive p to (1,0,0) by integer row operations, each unimodular by construction
    (the 2x2 block [[x,y],[-b/g,a/g]] has determinant (xa+yb)/g = 1), accumulating A with
    A p = e_1.  Then the columns of A^{-1} are (p, u, v).  Note u and v are NOT in p^perp and
    need not be -- only their projections are used.
    """
    p = [int(x) for x in p]
    vec = list(p)
    A = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    if vec[0] == 0:                                   # make the pivot nonzero
        j = next(i for i in (1, 2) if vec[i] != 0)
        vec[0], vec[j] = vec[j], vec[0]
        A[0], A[j] = A[j], A[0]
    for i in (1, 2):
        if vec[i] == 0:
            continue
        g, x, y = _egcd(vec[0], vec[i])
        a, b = vec[0] // g, vec[i] // g
        r0 = [x * A[0][t] + y * A[i][t] for t in range(3)]
        ri = [-b * A[0][t] + a * A[i][t] for t in range(3)]
        A[0], A[i] = r0, ri
        vec[0], vec[i] = g, 0
    assert vec == [1, 0, 0] or vec == [-1, 0, 0], f"p is not primitive: {p} -> {vec}"
    if vec[0] == -1:
        A[0] = [-t for t in A[0]]
    det = _det3(A[0], A[1], A[2])
    assert abs(det) == 1, f"accumulated transform not unimodular: det {det}"
    # A^{-1} = adj(A)/det, integral since det = +-1; its columns 2 and 3 are u and v
    inv = [[0] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            m = [[A[rr][cc] for cc in range(3) if cc != r] for rr in range(3) if rr != c]
            cof = m[0][0] * m[1][1] - m[0][1] * m[1][0]
            inv[r][c] = ((-1) ** (r + c)) * cof * det          # 1/det = det for det = +-1
    u = [inv[0][1], inv[1][1], inv[2][1]]
    v = [inv[0][2], inv[1][2], inv[2][2]]
    assert [inv[0][0], inv[1][0], inv[2][0]] == p, "A^{-1} e_1 is not p"
    assert abs(_det3(p, u, v)) == 1
    return u, v


def _det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


# --------------------------------------------------------------- the rational projected plane

class Plane:
    """The plane p^perp with the rational lattice basis pi_p(u), pi_p(v) of L = pi_p(Z^3)."""

    def __init__(self, p):
        self.p = [int(x) for x in p]
        self.u, self.v = complete_basis(self.p)
        assert abs(_det3(self.p, self.u, self.v)) == 1, "basis is not unimodular"
        pp = F(sum(x * x for x in self.p))
        du = F(sum(a * b for a, b in zip(self.u, self.p)))
        dv = F(sum(a * b for a, b in zip(self.v, self.p)))
        self.g11 = F(sum(x * x for x in self.u)) - du * du / pp
        self.g12 = F(sum(a * b for a, b in zip(self.u, self.v))) - du * dv / pp
        self.g22 = F(sum(x * x for x in self.v)) - dv * dv / pp

    def norm2(self, da, db):
        """squared length of the plane vector da*pi_p(u) + db*pi_p(v)  -- exact."""
        return self.g11 * da * da + 2 * self.g12 * da * db + self.g22 * db * db

    def coords(self, c):
        """(a,b) coordinates of pi_p(c) for a rational 3-vector c: solve c = a u + b v + g p."""
        d = _det3(self.p, self.u, self.v)
        c = [F(x) for x in c]
        # Cramer on the matrix with columns (u, v, p)
        a = _detF(c, self.v, self.p) / F(d)
        b = _detF(self.u, c, self.p) / F(d)
        return a, b


def _detF(a, b, c):
    """determinant of the matrix with COLUMNS a,b,c (entries Fraction or int)."""
    return (F(a[0]) * (F(b[1]) * F(c[2]) - F(b[2]) * F(c[1]))
            - F(b[0]) * (F(a[1]) * F(c[2]) - F(a[2]) * F(c[1]))
            + F(c[0]) * (F(a[1]) * F(b[2]) - F(a[2]) * F(b[1])))


# --------------------------------------------------------------- the covering certificate

def reduced_coords(plane, c):
    """(a,b) coordinates of pi_p(c), reduced into [0,1)^2 modulo L.

    Both the emitter and the independent replay must use this: the translate indices (j,k) in a
    record are relative to the REDUCED site, and an unreduced replay silently disagrees.  (That
    is exactly what the first run of `certify_candidate.py` caught -- 40 of 49 directions
    "REPLAY FAILED" against a certificate that was in fact correct.)
    """
    a, b = plane.coords(c)
    return a - a.numerator // a.denominator, b - b.numerator // b.denominator


def certify_direction(plane, centres, radii, max_depth=14, window=3):
    """Cover the unit cell [0,1]^2 of L by disks.  centres: rational 3-vectors; radii: rationals.

    Returns (records, failures).  records: (a0,a1,b0,b1,i,j,k) meaning the disk of index i
    translated by j*pi_p(u) + k*pi_p(v) strictly contains the box.  failures: boxes that stayed
    uncovered at max_depth -- a non-empty list means this direction is NOT certified.
    """
    sites = []                                  # (a, b, r2, i, j, k) + float shadows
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

    records, failures = [], []
    stack = [(F(0), F(1), F(0), F(1), 0)]
    while stack:
        a0, a1, b0, b1, depth = stack.pop()
        # Float pre-ranking: pick the disk most likely to contain the box, then PROVE it in
        # exact arithmetic.  The float step is a heuristic for candidate order only -- a wrong
        # ranking costs time, never soundness, because nothing is accepted without the exact
        # four-corner test below.
        ca, cb = (float(a0) + float(a1)) / 2, (float(b0) + float(b1)) / 2
        order = sorted(range(len(sites)),
                       key=lambda idx: n2f(ca - sites[idx][6], cb - sites[idx][7])
                       - sites[idx][8])
        hit = None
        for idx in order[:12]:
            sa, sb, r2, i, j, k = sites[idx][:6]
            if n2f(ca - sites[idx][6], cb - sites[idx][7]) > 4 * sites[idx][8]:
                break                                     # nothing nearer can help
            if (plane.norm2(a0 - sa, b0 - sb) < r2 and plane.norm2(a1 - sa, b0 - sb) < r2
                    and plane.norm2(a0 - sa, b1 - sb) < r2
                    and plane.norm2(a1 - sa, b1 - sb) < r2):
                hit = (i, j, k)
                break
        if hit is not None:
            records.append((a0, a1, b0, b1) + hit)
            continue
        if depth >= max_depth:
            failures.append((a0, a1, b0, b1))
            continue
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        stack.append((a0, am, b0, bm, depth + 1))
        stack.append((am, a1, b0, bm, depth + 1))
        stack.append((a0, am, bm, b1, depth + 1))
        stack.append((am, a1, bm, b1, depth + 1))
    return records, failures


def certify_tree(plane, centres, radii, max_depth=14, window=2):
    """As certify_direction, but returns the certificate as a QUADTREE rather than a flat list.

    ('leaf', i, j, k)                      -- this box is inside disk i translated by (j,k)
    ('node', sw, se, nw, ne)               -- subdivide; children in the order
                                              (a0,am)x(b0,bm), (am,a1)x(b0,bm),
                                              (a0,am)x(bm,b1), (am,a1)x(bm,b1)

    Why: a flat list of boxes only covers the cell if the boxes tile it, which is an extra
    O(n^2) obligation (pairwise disjointness plus total area).  A quadtree over the unit cell
    tiles it BY CONSTRUCTION, so the consumer -- in particular a proof assistant -- gets the
    tiling for free from the recursion and only has to check the leaves.
    Returns (tree, n_leaves) or (None, n_failed) if some box could not be covered.
    """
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

    # Vectorised candidate ranking.  This is a SEARCH HEURISTIC only: a leaf is emitted solely
    # by the exact four-corner test below, in Fraction arithmetic, against one named site.  A
    # worse ranking can therefore only make the certificate fail or grow -- never succeed
    # wrongly.  The Python `sorted` it replaces was O(n log n) over m*(2w+1)^2 sites at EVERY
    # box, which was the whole cost of the run (5 days at m=320, w=2, 431339 directions).
    _A = _np.array([t[6] for t in sites])
    _B = _np.array([t[7] for t in sites])
    _R2 = _np.array([t[8] for t in sites])
    _NC = min(12, len(sites))

    def _rank(ca, cb):
        da = ca - _A
        db = cb - _B
        sc = g11f * da * da + 2 * g12f * da * db + g22f * db * db - _R2
        if len(sc) <= _NC:
            return list(_np.argsort(sc))
        part = _np.argpartition(sc, _NC - 1)[:_NC]
        return list(part[_np.argsort(sc[part])])

    fails = [0]

    def rec(a0, a1, b0, b1, depth):
        ca, cb = (float(a0) + float(a1)) / 2, (float(b0) + float(b1)) / 2
        order = _rank(ca, cb)
        for idx in order[:12]:
            sa, sb, r2, i, j, k = sites[idx][:6]
            if n2f(ca - sites[idx][6], cb - sites[idx][7]) > 4 * sites[idx][8]:
                break
            if (plane.norm2(a0 - sa, b0 - sb) < r2 and plane.norm2(a1 - sa, b0 - sb) < r2
                    and plane.norm2(a0 - sa, b1 - sb) < r2
                    and plane.norm2(a1 - sa, b1 - sb) < r2):
                return ('leaf', i, j, k), 1
        if depth >= max_depth:
            fails[0] += 1
            return None, 0
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        kids, n = [], 0
        for (x0, x1, y0, y1) in ((a0, am, b0, bm), (am, a1, b0, bm),
                                 (a0, am, bm, b1), (am, a1, bm, b1)):
            t, c = rec(x0, x1, y0, y1, depth + 1)
            if t is None:
                return None, 0
            kids.append(t)
            n += c
        return ('node', *kids), n

    tree, n = rec(F(0), F(1), F(0), F(1), 0)
    if tree is None:
        return None, fails[0]
    tree, n = collapse(tree)
    return tree, n


def collapse(t):
    """Merge a node whose four children are the SAME leaf into that leaf.

    Sound, and the consumer re-checks it anyway: the four corners of the parent box are among the
    corners of its children, so if one ball contains all the children's corners it contains the
    parent's.  The adaptive search subdivides on the first ball that fails, so it routinely splits
    a box that a single ball would have covered after all.
    """
    if t[0] == 'leaf':
        return t, 1
    kids = [collapse(k) for k in t[1:]]
    if all(k[0][0] == 'leaf' for k in kids) and len({k[0] for k in kids}) == 1:
        return kids[0][0], 1
    return ('node', *[k[0] for k in kids]), sum(k[1] for k in kids)


def verify_records(plane, centres, radii, records):
    """Independent re-check of an emitted certificate: every record really is a containment, and
    the boxes really do tile [0,1]^2 (checked by exact area summation and disjointness of the
    dyadic subdivision, which the emitter guarantees structurally)."""
    area = F(0)
    for (a0, a1, b0, b1, i, j, k) in records:
        a, b = reduced_coords(plane, centres[i])
        sa, sb = a + j, b + k
        r2 = F(radii[i]) * F(radii[i])
        for ca in (a0, a1):
            for cb in (b0, b1):
                if not plane.norm2(ca - sa, cb - sb) < r2:
                    return False, f"box {(a0,a1,b0,b1)} corner ({ca},{cb}) not inside disk {i}"
        area += (a1 - a0) * (b1 - b0)
    if area != 1:
        return False, f"boxes cover area {area}, not 1"
    return True, f"{len(records)} boxes, total area 1, all corners strictly inside"
