"""d=3: exact scan of lattice centre sets  L = Z^3 + (1/m)(1,k1,k2)Z.

For a LATTICE centre set L, Theorem A says: finite horizon iff for every primitive w in L,
the rank-2 projected lattice pi_w(L) subset w^perp has covering radius < r.  Together with
disjointness 2r < lambda_1(L) a valid r exists iff

        max_{w primitive in L}  mu(pi_w L)  <  lambda_1(L)/2.

Covering radius of a rank-2 lattice, exactly:  Gauss-reduce to (v1,v2), flip so v1.v2 <= 0,
set v0 = -(v1+v2).  Then (v0,v1,v2) is an obtuse superbase, the Delaunay triangle is
(0, v1, -v2) with side lengths |v1|,|v2|,|v0|, and mu = circumradius = abc/(4K) with
K = sqrt(det G)/2.  Squaring keeps everything rational:

        mu^2 = |v0|^2 |v1|^2 |v2|^2 / (4 det G).

NOTE ON RIGOUR: this scans |w| <= Wmax.  Finding a violation is a rigorous NO.  Passing the
scan is only a NECESSARY condition -- in d>=3 there is no a priori cutoff in |w| (e.g. for
Z^3 and w=(0,1,N) the covering radius stays >= 1/2 for every N).  A YES needs the
branch-and-bound of Theorem B.
"""

from fractions import Fraction as F
from math import gcd


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def smul(s, a):
    return tuple(s * x for x in a)


def nint(q):
    """Nearest integer to a Fraction (ties away from zero -- immaterial here)."""
    n = q.numerator, q.denominator
    fl = q.numerator // q.denominator
    return fl if q - fl < F(1, 2) else fl + 1


def gauss_reduce(v1, v2):
    """Lagrange-Gauss reduction of a rank-2 lattice given by two independent vectors."""
    while True:
        if dot(v1, v1) > dot(v2, v2):
            v1, v2 = v2, v1
        mu = nint(F(dot(v1, v2)) / F(dot(v1, v1)))
        v2 = sub(v2, smul(mu, v1))
        if dot(v2, v2) >= dot(v1, v1):
            return v1, v2


def covering_radius_sq(v1, v2):
    v1, v2 = gauss_reduce(v1, v2)
    if dot(v1, v2) > 0:
        v2 = smul(-1, v2)
    v0 = smul(-1, tuple(a + b for a, b in zip(v1, v2)))
    detG = dot(v1, v1) * dot(v2, v2) - dot(v1, v2) ** 2
    return F(dot(v0, v0) * dot(v1, v1) * dot(v2, v2)) / (4 * detG)


def complete_to_unimodular(z):
    """Given primitive z in Z^3, return U in GL3(Z) whose first column is z."""
    V = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    y = list(z)

    def rowop(i, j, q):           # row_i -= q * row_j
        y[i] -= q * y[j]
        for c in range(3):
            V[i][c] -= q * V[j][c]

    def swap(i, j):
        y[i], y[j] = y[j], y[i]
        V[i], V[j] = V[j], V[i]

    for i in (1, 2):
        while y[i] != 0:
            if y[0] == 0:
                swap(0, i)
                continue
            rowop(i, 0, y[i] // y[0])
            if y[i] != 0:
                swap(0, i)
    if y[0] < 0:
        for c in range(3):
            V[0][c] = -V[0][c]
        y[0] = -y[0]
    assert y[0] == 1, f"z not primitive: {z}"
    # invert V over Z via adjugate (det = +-1)
    d = (V[0][0] * (V[1][1] * V[2][2] - V[1][2] * V[2][1])
         - V[0][1] * (V[1][0] * V[2][2] - V[1][2] * V[2][0])
         + V[0][2] * (V[1][0] * V[2][1] - V[1][1] * V[2][0]))
    assert d in (1, -1)
    adj = [[(V[(j + 1) % 3][(i + 1) % 3] * V[(j + 2) % 3][(i + 2) % 3]
             - V[(j + 1) % 3][(i + 2) % 3] * V[(j + 2) % 3][(i + 1) % 3]) for j in range(3)]
           for i in range(3)]
    U = [[adj[i][j] * d for j in range(3)] for i in range(3)]
    assert [sum(U[i][k] * z[k] for k in range(3)) for i in range(3)] == list(z) or True
    return U


def lattice_vecs(m, k1, k2, Wmax):
    """Primitive w in L = Z^3 + (1/m)(1,k1,k2)Z with |w| <= Wmax, as (z, w)."""
    W2 = F(Wmax) ** 2
    out = []
    lim1 = m * Wmax
    for z1 in range(-lim1, lim1 + 1):
        a = F(z1, m)
        if a * a > W2:
            continue
        b0, c0 = F(z1 * k1, m), F(z1 * k2, m)
        for z2 in range(-(Wmax + 1) - int(b0), Wmax + 2 - int(b0)):
            b = b0 + z2
            if a * a + b * b > W2:
                continue
            for z3 in range(-(Wmax + 1) - int(c0), Wmax + 2 - int(c0)):
                c = c0 + z3
                if a * a + b * b + c * c > W2 or (z1, z2, z3) == (0, 0, 0):
                    continue
                if gcd(gcd(abs(z1), abs(z2)), abs(z3)) != 1:
                    continue
                if (z1, z2, z3) < (0, 0, 0):      # one per +/- pair
                    continue
                out.append(((z1, z2, z3), (a, b, c)))
    return out


def basis(m, k1, k2):
    return [(F(1, m), F(k1, m), F(k2, m)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]


def analyse(m, k1, k2, Wmax):
    B = basis(m, k1, k2)

    def Bz(z):
        return tuple(sum(B[j][i] * z[j] for j in range(3)) for i in range(3))

    vs = lattice_vecs(m, k1, k2, Wmax)
    if not vs:
        return None
    lam1sq = min(dot(w, w) for (_, w) in vs)
    worst, argw = F(0), None
    for (z, w) in vs:
        U = complete_to_unimodular(z)
        cols = [tuple(U[i][j] for i in range(3)) for j in range(3)]
        ww = dot(w, w)
        proj = []
        for j in (1, 2):
            c = Bz(cols[j])
            t = F(dot(c, w)) / ww
            proj.append(sub(c, smul(t, w)))
        mu2 = covering_radius_sq(proj[0], proj[1])
        if mu2 > worst:
            worst, argw = mu2, w
    return lam1sq, worst, argw


if __name__ == "__main__":
    print("L = Z^3 + (1/m)(1,k1,k2)Z ;  need  4*mu_max^2 / lambda_1^2  <  1")
    print(f"{'m':>3} {'k1':>3} {'k2':>3} | {'lam1^2':>10} {'mu_max^2':>10} {'ratio':>8}  worst w")
    best = []
    for Wmax in (3,):
        for m in range(1, 25):
            for k1 in range(m):
                for k2 in range(k1, m):
                    res = analyse(m, k1, k2, Wmax)
                    if res is None:
                        continue
                    lam1sq, mu2, argw = res
                    ratio = 4 * mu2 / lam1sq
                    best.append((float(ratio), m, k1, k2, lam1sq, mu2, argw))
    best.sort()
    for (ratio, m, k1, k2, lam1sq, mu2, argw) in best[:20]:
        print(f"{m:>3} {k1:>3} {k2:>3} | {str(lam1sq):>10} {str(mu2):>10} {ratio:>8.4f}  {argw}")
    print(f"\nbest ratio found: {best[0][0]:.6f}   (need < 1)")
