"""d=3 finite-horizon verifier and search, built on Theorem A' (effective criterion).

Centre set  Ccal = C + Z^3,  C finite (NOT a lattice -- lattices are impossible, Heppes 1960).
Balls of common radius r.  Conditions:
  (D)  disjointness:            min torus distance between distinct centres > 2r
  (H)  hyperplane conditions:   for every primitive n with |n| <= 1/(2r),
                                G_n := maxgap{<c,n> mod 1}/|n|  <  2r
  (L)  line conditions:         for every primitive p, mu_p < r, where mu_p = covering radius
                                of pi_p(Ccal) in p^perp.
Theorem A' makes (L) finite:
  * mu_p <= (d-1)/(2 lambda_1(Z^3 ∩ p^perp)) = 1/lambda_1(Z^3 ∩ p^perp), so mu_p < r unless
    p ⊥ n for some integer n with |n| <= 1/r.
  * for p ⊥ n:  mu_p <= sqrt( (G_n/2)^2 + (|n|/(2|p|))^2 ), so once (H) holds for n only
    |p| <= (|n|/2)/sqrt(r^2 - (G_n/2)^2) needs explicit checking.

Covering radius of pi_p(Ccal) (= finite point set in the flat torus R^2/pi_p(Z^3)) is bounded
ABOVE rigorously by a grid + Lipschitz argument: dist(.,S) is 1-Lipschitz, so
    mu <= max over grid + (|b1|+|b2|)/(2K)
for a K x K grid in the reduced basis (b1,b2).  An upper bound is exactly what certifying
mu_p < r requires -- never an underestimate.  Floating point here is for SEARCH; the winner
gets an exact rational certificate separately.
"""

import math
from itertools import product

# ---------------------------------------------------------------- integer helpers

def igcd(*a):
    g = 0
    for x in a:
        g = math.gcd(g, abs(int(x)))
    return g


def primitive_vecs(maxnorm):
    """Primitive integer 3-vectors with |n| <= maxnorm, one per +/- pair."""
    B = int(math.floor(maxnorm))
    out = []
    for x in range(0, B + 1):
        for y in range(-B, B + 1):
            for z in range(-B, B + 1):
                if (x, y, z) <= (0, 0, 0):
                    continue
                if x * x + y * y + z * z > maxnorm ** 2 + 1e-12:
                    continue
                if igcd(x, y, z) == 1:
                    out.append((x, y, z))
    return out


def kernel_basis(n):
    """Basis of Z^3 ∩ n^perp for primitive n."""
    # z0 with <n,z0> = 1
    g, z0 = _bezout3(n)
    assert g == 1
    cands = []
    for i in range(3):
        e = [0, 0, 0]
        e[i] = 1
        cands.append(tuple(e[j] - n[i] * z0[j] for j in range(3)))
    for a in range(3):
        for b in range(a + 1, 3):
            u, v = cands[a], cands[b]
            cr = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
            if any(cr):
                return u, v
    raise RuntimeError("no kernel basis")


def _bezout3(n):
    g1, x1, y1 = _egcd(n[0], n[1])
    g, x2, y2 = _egcd(g1, n[2])
    return g, (x2 * x1, x2 * y1, y2)


def _egcd(a, b):
    if b == 0:
        return (abs(a), 1 if a >= 0 else -1, 0)
    g, x, y = _egcd(b, a % b)
    return g, y, x - (a // b) * y


# ---------------------------------------------------------------- geometry

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def maxgap_mod1(vals):
    s = sorted(set(round(v % 1.0, 12) for v in vals))
    if len(s) == 1:
        return 1.0
    g = max(s[i + 1] - s[i] for i in range(len(s) - 1))
    return max(g, s[0] + 1.0 - s[-1])


def gauss_reduce2(b1, b2):
    while True:
        if dot(b1, b1) > dot(b2, b2):
            b1, b2 = b2, b1
        mu = round(dot(b1, b2) / dot(b1, b1))
        b2 = tuple(b2[i] - mu * b1[i] for i in range(len(b2)))
        if dot(b2, b2) >= dot(b1, b1) - 1e-15:
            return b1, b2


def covering_radius_upper(T, b1, b2, K=18):
    """Upper bound on covering radius of  T + Z b1 + Z b2  in the plane they span (2-D coords)."""
    b1, b2 = gauss_reduce2(b1, b2)
    det = b1[0] * b2[1] - b1[1] * b2[0]
    if abs(det) < 1e-14:
        return float("inf")
    # express each t in T in lattice coordinates
    Tc = [((t[0] * b2[1] - t[1] * b2[0]) / det, (b1[0] * t[1] - b1[1] * t[0]) / det) for t in T]
    worst = 0.0
    for i in range(K):
        for j in range(K):
            a, b = i / K, j / K
            best = float("inf")
            for (ta, tb) in Tc:
                da, db = a - ta, b - tb
                da -= math.floor(da + 0.5)
                db -= math.floor(db + 0.5)
                for oa in (-1, 0, 1):
                    for ob in (-1, 0, 1):
                        ea, eb = da + oa, db + ob
                        dx = ea * b1[0] + eb * b2[0]
                        dy = ea * b1[1] + eb * b2[1]
                        d2 = dx * dx + dy * dy
                        if d2 < best:
                            best = d2
            worst = max(worst, math.sqrt(best))
    slack = (math.hypot(*b1) + math.hypot(*b2)) / (2 * K)
    return worst + slack


def mu_p(C, p, K=18):
    """Upper bound on covering radius of pi_p(C + Z^3) inside p^perp."""
    pn = math.sqrt(dot(p, p))
    ph = tuple(x / pn for x in p)
    # orthonormal basis of p^perp
    tmp = (1.0, 0.0, 0.0) if abs(ph[0]) < 0.9 else (0.0, 1.0, 0.0)
    e1 = tuple(tmp[i] - dot(tmp, ph) * ph[i] for i in range(3))
    ln = math.sqrt(dot(e1, e1))
    e1 = tuple(x / ln for x in e1)
    e2 = (ph[1] * e1[2] - ph[2] * e1[1], ph[2] * e1[0] - ph[0] * e1[2], ph[0] * e1[1] - ph[1] * e1[0])

    def to2(v):
        return (dot(v, e1), dot(v, e2))

    # basis of pi_p(Z^3): project two integer vectors completing p
    u, v = kernel_basis_for_projection(p)
    b1, b2 = to2(u), to2(v)
    T = [to2(c) for c in C]
    try:
        from covrad import covering_radius
        import numpy as _np
        return covering_radius(_np.array(T), b1, b2)
    except ImportError:
        return covering_radius_upper(T, b1, b2, K)


def kernel_basis_for_projection(p):
    """Two vectors whose projections form a BASIS of pi_p(Z^3).

    Correct construction: complete p to a Z-basis (p, c2, c3) of Z^3 with a unimodular
    matrix; then pi_p(c2), pi_p(c3) is a basis of pi_p(Z^3) = Z^3/Zp.

    An earlier version instead picked the smallest-area pair from a generating triple.
    That is WRONG -- a generating triple of a rank-2 lattice need not contain a basis pair --
    and it returned a sublattice of index 2 or 3 for 23 of the 49 primitive directions with
    |p| <= 3, inflating every covering radius.  Guarded by the assertion below.
    """
    from horizon3d import complete_to_unimodular
    U = complete_to_unimodular(tuple(int(x) for x in p))
    cols = [tuple(U[i][j] for i in range(3)) for j in range(3)]
    pp = dot(p, p)
    out = []
    for j in (1, 2):
        c = cols[j]
        t = dot(c, p) / pp
        out.append(tuple(c[i] - t * p[i] for i in range(3)))
    a, b = out
    cr = (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    area = math.sqrt(dot(cr, cr))
    assert abs(area - 1.0 / math.sqrt(pp)) < 1e-9 * max(1.0, area), (
        f"projected lattice covolume {area} != 1/|p| = {1/math.sqrt(pp)} for p={p}")
    return a, b


# ---------------------------------------------------------------- the verifier

def torus_dmin(C):
    """Min torus distance between DISTINCT centres.  Returns 0.0 if two centres coincide.

    NB: an earlier version filtered  1e-12 < d,  intending to skip the i==j self-distance.
    That also silently discarded COINCIDENT DISTINCT centres: feeding a shift t in L gave
    53 duplicate pairs at distance 0 while this function cheerfully reported 0.239, so the
    disjointness test passed on a configuration with 53 pairs of superimposed spheres.
    i != j already excludes the self-distance; no magnitude filter is correct here.
    """
    best = float("inf")
    for i, ci in enumerate(C):
        for j, cj in enumerate(C):
            if i == j:
                continue
            for o in product((-1, 0, 1), repeat=3):
                d = math.sqrt(sum((ci[k] - cj[k] + o[k]) ** 2 for k in range(3)))
                if d < best:
                    best = d
    return best


def verify(C, r, K=18, verbose=False):
    """Returns (ok, report). Uses Theorem A'. Upper bounds throughout, so ok=True is meaningful."""
    rep = {}
    ndist = len({tuple(round(x, 12) for x in c) for c in C})
    if ndist != len(C):
        return False, dict(rep, fail=f"degenerate: {len(C)} centres but only {ndist} distinct")
    if 2 * r >= 1.0:
        return False, dict(rep, fail=f"2r={2*r} >= 1: sphere meets its own Z^3 translate")
    dmin = torus_dmin(C)
    rep["dmin"] = dmin
    if dmin <= 2 * r:
        return False, dict(rep, fail=f"disjointness: dmin={dmin:.5f} <= 2r={2*r:.5f}")

    # (H) hyperplane conditions
    worstH, argH = 0.0, None
    for n in primitive_vecs(1.0 / (2 * r)):
        nn = math.sqrt(dot(n, n))
        G = maxgap_mod1([dot(c, n) for c in C]) / nn
        if G > worstH:
            worstH, argH = G, n
        if G >= 2 * r:
            return False, dict(rep, fail=f"hyperplane n={n}: G={G:.5f} >= 2r={2*r:.5f}",
                               fail_n=n, fail_G=G)
    rep["worst_G"], rep["arg_G"] = worstH, argH

    # (L) line conditions, restricted by transference to p ⊥ n with |n| <= 1/r
    worstL, argL, checked = 0.0, None, 0
    for n in primitive_vecs(1.0 / r):
        nn = math.sqrt(dot(n, n))
        G = maxgap_mod1([dot(c, n) for c in C]) / nn
        disc = r * r - (G / 2) ** 2
        if disc <= 0:
            return False, dict(rep, fail=f"hyperplane n={n} leaves no room: G={G:.5f}")
        Pmax = (nn / 2) / math.sqrt(disc)
        u, v = kernel_basis(n)
        R = int(Pmax / min(math.sqrt(dot(u, u)), math.sqrt(dot(v, v)))) + 2
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                p = tuple(a * u[i] + b * v[i] for i in range(3))
                if p == (0, 0, 0) or igcd(*p) != 1 or p[0] < 0 or (p[0] == 0 and (p[1] < 0 or (p[1] == 0 and p[2] < 0))):
                    continue
                if dot(p, p) > Pmax ** 2:
                    continue
                m = mu_p(C, p, K)
                checked += 1
                if m > worstL:
                    worstL, argL = m, p
                if m >= r:
                    # return the witness structurally; callers must not parse the message
                    return False, dict(rep, fail=f"line p={p} (perp {n}): mu={m:.5f} >= r={r:.5f}",
                                       fail_p=p, fail_n=n, fail_mu=m)
    rep["worst_mu"], rep["arg_mu"], rep["n_lines_checked"] = worstL, argL, checked
    return True, rep


if __name__ == "__main__":
    # sanity: Z^3 alone must FAIL, and the failure should be a hyperplane/line, not disjointness
    print("--- control: C = {0} (plain Z^3), r just under 1/2 ---")
    ok, rep = verify([(0.0, 0.0, 0.0)], 0.49)
    print("ok =", ok, "|", rep.get("fail", rep))

    print("\n--- control: BCC = {0, (.5,.5,.5)}, r just under lambda1/2 ---")
    Cb = [(0.0, 0.0, 0.0), (0.5, 0.5, 0.5)]
    dm = torus_dmin(Cb)
    ok, rep = verify(Cb, 0.99 * dm / 2)
    print(f"dmin={dm:.5f}  ok =", ok, "|", rep.get("fail", rep))
