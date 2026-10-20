"""The direction set 𝒫 (Section 4.5 of the paper) in EXACT integer/rational arithmetic.

The covering certificate is exact, but it certifies the 49 directions that floating-point code
chose.  Completeness of that set is therefore the last place a float could hide, and it is the
one place where being wrong is silent: a direction omitted from P(rho) is never tested at all.

Everything in the definition of 𝒫 is rational once squared, which is the whole trick:

    |n| <= CT/rho          <=>   12 rho^2 |n|^2 <= 7           (CT^2 = 7/12, exactly)
    G_n = maxgap/|n|       so    (G_n/2)^2 = maxgap^2/(4|n|^2)  is rational
    |p| <= (|n|/2)/sqrt(rho^2-(G_n/2)^2)
                           <=>   |p|^2 (rho^2 - (G_n/2)^2) <= |n|^2/4

No square root is ever taken and CT never appears as a decimal.  The heights t_i = <c_i,n> mod 1
are rationals with denominator dividing that of the centres, so maxgap is exact too.

Enumeration inside a plane: K = {x in Z^3 : <x,n> = 0} is spanned by e_i - n_i w for any w with
<n,w> = 1; reduce those three generators to a basis by integer row reduction, Gauss-reduce it,
and bound the coefficients by the standard reduced-basis inequality |a|^2 g11 <= (4/3)R^2.

Run: python3 -u code/enumerate_exact.py
"""

import sys
from fractions import Fraction as F
from math import gcd, isqrt

from certify import _egcd

CT2 = F(7, 12)                     # CT^2 where CT = sqrt(7/3)/2


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def primitive_normals(rho):
    """All primitive n (up to sign) with |n| <= CT/rho, by the exact test 12 rho^2 |n|^2 <= 7."""
    bound2 = CT2 / (rho * rho)                       # |n|^2 <= CT^2/rho^2
    N = isqrt(int(bound2)) + 1
    out = []
    for a in range(0, N + 1):
        for b in range(-N, N + 1):
            for c in range(-N, N + 1):
                if (a, b, c) == (0, 0, 0):
                    continue
                if a == 0 and (b < 0 or (b == 0 and c < 0)):
                    continue                          # one of each +-pair
                if gcd(gcd(abs(a), abs(b)), abs(c)) != 1:
                    continue
                if a * a + b * b + c * c <= bound2:
                    out.append((a, b, c))
    return out


def maxgap_exact(C, n):
    """Largest cyclic gap of {<c_i,n> mod 1}, exactly.  C: rational 3-vectors."""
    hs = sorted({(_dot(c, n)) % 1 for c in C})
    if len(hs) == 1:
        return F(1)
    gaps = [hs[i + 1] - hs[i] for i in range(len(hs) - 1)] + [1 - hs[-1] + hs[0]]
    return max(gaps)


def kernel_basis(n):
    """Integer basis of K = {x in Z^3 : <x,n> = 0}, for primitive n."""
    g01, x0, x1 = _egcd(n[0], n[1])
    g, y, z = _egcd(g01, n[2])
    assert g == 1, f"n not primitive: {n}"
    w = (y * x0, y * x1, z)
    assert _dot(n, w) == 1
    # phi(x) = x - <n,x> w projects Z^3 onto K, so phi(e_i) = e_i - n_i w generate it
    gens = [tuple((1 if i == j else 0) - n[i] * w[j] for j in range(3)) for i in range(3)]
    # integer row reduction to a basis of the span (rank 2)
    rows = [list(g_) for g_ in gens]
    basis = []
    for col in range(3):
        piv = [r for r in rows if r[col] != 0]
        if not piv:
            continue
        # reduce all rows against the one with smallest |entry| in this column, gcd-style
        while len([r for r in rows if r[col] != 0]) > 1:
            piv = sorted([r for r in rows if r[col] != 0], key=lambda r: abs(r[col]))
            p0 = piv[0]
            for r in piv[1:]:
                q = r[col] // p0[col]
                for t in range(3):
                    r[t] -= q * p0[t]
        p0 = next(r for r in rows if r[col] != 0)
        basis.append(tuple(p0))
        rows = [r for r in rows if r is not p0 and any(r)]
        if len(basis) == 2:
            break
    assert len(basis) == 2, f"kernel of {n} did not reduce to rank 2: {basis}"
    assert all(_dot(b, n) == 0 for b in basis)
    return basis


def gauss_reduce_int(u, v):
    """Gauss (Lagrange) reduction of an integer rank-2 basis, exact."""
    while True:
        if _dot(u, u) > _dot(v, v):
            u, v = v, u
        q = int(round(F(_dot(u, v), _dot(u, u))))
        if q == 0:
            return u, v
        v = tuple(v[i] - q * u[i] for i in range(3))
        if _dot(v, v) >= _dot(u, u):
            return u, v


def primitive_in_plane(n, cap2):
    """Primitive p in Z^3 with <p,n> = 0 and |p|^2 <= cap2 (a Fraction).  Up to sign."""
    u, v = gauss_reduce_int(*kernel_basis(n))
    g11, g22 = _dot(u, u), _dot(v, v)
    # for a reduced basis, |a|^2 g11 <= (4/3)|x|^2 and likewise for b
    amax = isqrt(int(F(4, 3) * cap2 / g11)) + 1
    bmax = isqrt(int(F(4, 3) * cap2 / g22)) + 1
    out = []
    for a in range(-amax, amax + 1):
        for b in range(-bmax, bmax + 1):
            p = tuple(a * u[i] + b * v[i] for i in range(3))
            if p == (0, 0, 0):
                continue
            if p[0] < 0 or (p[0] == 0 and (p[1] < 0 or (p[1] == 0 and p[2] < 0))):
                continue
            if gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2])) != 1:
                continue
            if _dot(p, p) <= cap2:
                out.append(p)
    return out


def direction_set_exact(C_big, rho, verbose=True):
    """P(rho), exactly.  C_big: the rational centres of the largest balls.

    Returns (set of p, list of (n, G_n, cap2)) and asserts the k=2 hypothesis G_n < 2 rho for
    every primitive |n| <= 1/(2 rho) -- which, with G_n <= 1/|n|, is automatic beyond it.
    """
    ns = primitive_normals(rho)
    rho2 = rho * rho
    P, rows, bad = set(), [], []
    for n in ns:
        nn = _dot(n, n)
        mg = maxgap_exact(C_big, n)
        Gn2 = mg * mg / nn                        # G_n^2
        if Gn2 >= 4 * rho2:                       # G_n >= 2 rho: free line (k=2 fails)
            bad.append((n, mg))
            continue
        denom = rho2 - Gn2 / 4
        cap2 = F(nn, 4) / denom
        ps = primitive_in_plane(n, cap2)
        P.update(ps)
        rows.append((n, mg, nn, cap2, len(ps)))
    if verbose:
        print(f"    primitive normals |n| <= CT/rho : {len(ns)}")
        print(f"    k=2 hypothesis G_n < 2 rho      : "
              f"{'HOLDS for all' if not bad else 'FAILS at ' + str(bad[:3])}")
        print(f"    directions in P(rho)            : {len(P)}")
    return P, rows, bad


if __name__ == "__main__":
    from certify_candidate import R_FCC, exact_centres

    C, R, sp = exact_centres()
    C_big = [c for c, s in zip(C, sp) if s == "fcc"]
    rho = R_FCC
    print(f"exact A' enumeration at rho = {rho} = {float(rho):.6f}, "
          f"C_big = {len(C_big)} FCC centres\n")
    P, rows, bad = direction_set_exact(C_big, rho)

    # ---- adversarial comparison with the floating-point DirectionSet
    import numpy as np

    from fastratio import DirectionSet
    Cf = np.array([[float(x) for x in c] for c in C_big])
    ds = DirectionSet(float(rho), C=Cf, budget_mb=1400.0)
    Pf = set()
    for d in ds.dirs:
        p = tuple(int(round(x)) for x in d.p)
        if p[0] < 0 or (p[0] == 0 and (p[1] < 0 or (p[1] == 0 and p[2] < 0))):
            p = tuple(-x for x in p)
        Pf.add(p)
    missing = P - Pf
    extra = Pf - P
    print(f"\n    float DirectionSet              : {len(Pf)} (up to sign)")
    print(f"    in EXACT set but NOT in float   : {len(missing)}"
          + (f"  <-- {sorted(missing)[:12]}" if missing else "  (none)"))
    print(f"    in float set but not exact      : {len(extra)}"
          + (f"  {sorted(extra)[:12]}" if extra else "  (none)"))
    print(f"\n    {'FLOAT SET IS COMPLETE' if not missing else 'FLOAT SET IS INCOMPLETE'}")
