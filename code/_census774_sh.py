"""Stage C3 census, in exactly the shape the Lean proof will take (our internal notes, Stage C blueprint).

For each of the 24 special hyperplanes n (directions P with a D4 normal of norm^2 2 or 4):
  route 1 (big balls on D4*, Flag.cover in dim 2): P is blocked unless P is orthogonal to some z in D4 whose
    projection y = pi_{n perp} z is nonzero with |y|^2 < T_n = (7/12) / (r^2 - delta_n^2);
    delta_n = 1/(4|n|) if sum(n) is odd, 1/(2|n|) if even (the D4* heights along n).
  exceptional planes H = {n, z}^perp: integer basis a, b; a direction p0 in H blocked by the skeleton with margin delta;
  route 2: P = alpha a + beta b (coprime) is blocked once |P|^2 > Gram(a,b) / (4 delta (2 r_min - delta)).
  census: the remaining (alpha, beta).
usage: d4_lean_census.py [skeleton.npz]   (prints a summary; writes results/d4-lean-census.json)
"""
import itertools
import os
import json
import math
import sys
from fractions import Fraction
import numpy as np
import d4lib as L

src = sys.argv[1] if len(sys.argv) > 1 else "../results/d4-skel-D4star6.npz"
z = np.load(src)
C, rad = z["C"] % 1, z["rad"]
R = 0.4999
RMIN = 0.100098


def special_normals():
    out = []
    for i in range(4):
        v = [0] * 4; v[i] = 1; out.append(tuple(v))
    for i, j in itertools.combinations(range(4), 2):
        for s in (1, -1):
            v = [0] * 4; v[i] = 1; v[j] = s; out.append(tuple(v))
    for s in itertools.product((1, -1), repeat=3):
        out.append((1,) + s)
    return out


def proj_perp(n, x):
    n = np.array(n, float); x = np.array(x, float)
    return x - (x @ n) / (n @ n) * n


def canon_plane(normals):
    """canonical key of the plane orthogonal to two integer normals: its primitive Pluecker vector."""
    B = L.perp_basis(normals)            # 4 x 2 orthonormal basis of the plane
    # integer basis of Z^4 cap H via the kernel of the 2x4 normal matrix
    M = np.array(normals, dtype=object)
    import sympy
    K = sympy.Matrix(M.tolist()).nullspace()
    vecs = []
    for k in K:
        den = math.lcm(*[int(sympy.fraction(x)[1]) for x in k])
        v = [int(x * den) for x in k]
        g = math.gcd(*v); vecs.append([x // g for x in v])
    # saturate: integer basis of the lattice Z^4 cap span(vecs) via LLL of a generating set
    a, b = vecs
    U = L.unimodular_completion([tuple(n) for n in normals]) if False else None
    return a, b


def int_basis(normals):
    """an integer basis of Z^4 cap {normals}^perp (exact: Hermite normal form of the kernel)."""
    import sympy
    from sympy.matrices.normalforms import hermite_normal_form
    M = sympy.Matrix(normals)
    K = M.nullspace()
    cols = []
    for k in K:
        den = math.lcm(*[int(sympy.fraction(x)[1]) for x in k])
        cols.append([int(x * den) for x in k])
    # Z^4 cap span: saturate by searching small combinations is overkill; use the dual trick:
    # x in span and integer <=> x integer and M x = 0; HNF of the kernel lattice via sympy's smith-free approach:
    # the kernel of an integer matrix over Z has a basis given by the last columns of a unimodular U with M U = [H | 0].
    A = sympy.Matrix(normals).T  # 4 x 2
    # column-style: find unimodular V (4x4) with M V = [H 0]
    Mm = [list(map(int, r)) for r in normals]
    V = [[int(i == j) for j in range(4)] for i in range(4)]
    rows = [r[:] for r in Mm]
    # integer column reduction (extended gcd on columns)
    def colop(i, j, q):   # col_i -= q col_j
        for r in rows: r[i] -= q * r[j]
        for r in V: r[i] -= q * r[j]
    def swap(i, j):
        for r in rows: r[i], r[j] = r[j], r[i]
        for r in V: r[i], r[j] = r[j], r[i]
    piv = 0
    for r in range(len(rows)):
        while True:
            nz = [c for c in range(piv, 4) if rows[r][c] != 0]
            if len(nz) <= 1:
                break
            c0 = min(nz, key=lambda c: abs(rows[r][c]))
            for c in nz:
                if c != c0:
                    colop(c, c0, rows[r][c] // rows[r][c0])
        nz = [c for c in range(piv, 4) if rows[r][c] != 0]
        if nz:
            swap(piv, nz[0]); piv += 1
    basis = [[V[i][c] for i in range(4)] for c in range(piv, 4)]
    Bm = np.array(basis, float)
    red = L.lll(Bm.T)
    red = np.rint(red).astype(int).T
    return [list(map(int, v)) for v in red]


def margin(p):
    h, _ = L.subspace_hole(C, rad, [tuple(p)])
    return -h


normals = special_normals()
planes = {}
for n in normals:
    nn = sum(v * v for v in n)
    delta = 1 / (4 * math.sqrt(nn)) if sum(n) % 2 else 1 / (2 * math.sqrt(nn))
    T = (7 / 12) / (R * R - delta * delta)
    found = 0
    for zz in itertools.product(range(-3, 4), repeat=4):
        if sum(zz) % 2:
            continue
        y = proj_perp(n, zz)
        y2 = y @ y
        if y2 < 1e-9 or y2 >= T:
            continue
        pl = [n[i] * zz[j] - n[j] * zz[i] for i, j in itertools.combinations(range(4), 2)]
        g = math.gcd(*pl); pl = tuple(x // g for x in pl); pl = max(pl, tuple(-x for x in pl))
        if pl not in planes:
            planes[pl] = {"normals": [list(n), list(zz)], "via": []}
        planes[pl]["via"].append((n, zz))
        found += 1
for pl in planes.values():
    pl["basis"] = int_basis(pl["normals"])
print(f"{len(normals)} special hyperplanes; {len(planes)} exceptional planes", flush=True)

open_dirs = set()
for rep in []:
    for g in L.signed_perms(4):
        v = tuple(int(x) for x in np.array(g) @ np.array(rep))
        if v < tuple(-x for x in v):
            v = tuple(-x for x in v)
        open_dirs.add(v)


def canon(v):
    g = math.gcd(*v); v = tuple(x // g for x in v)
    return max(v, tuple(-x for x in v))


census = set()
summary = []
SH, NSH = int(os.environ.get('SH', 0)), int(os.environ.get('NSH', 1))
_items = list(enumerate(sorted(planes.items())))
if os.environ.get('REV'):
    _items = _items[::-1]
for ii, (key, P) in _items:
    if ii % NSH != SH:
        continue
    a, b = (np.array(v) for v in P["basis"])
    G = int((a @ a) * (b @ b) - (a @ b) ** 2)
    best = None
    for al, be in itertools.product(range(-4, 5), repeat=2):
        if math.gcd(al, be) != 1:
            continue
        p0 = canon(tuple(int(x) for x in al * a + be * b))
        if p0 in open_dirs:
            continue
        m = margin(p0)
        if best is None or m > best[0]:
            best = (m, p0)
    dl = math.floor(best[0] * 0.95 * 1000) / 1000
    cap = G / (4 * dl * (2 * RMIN - dl)) if dl > 0 else math.inf
    cnt = 0
    lim = int(math.ceil(math.sqrt(cap))) + 2
    for al in range(-lim * 4, lim * 4 + 1):
        for be in range(-lim * 4, lim * 4 + 1):
            if math.gcd(al, be) != 1:
                continue
            Pv = al * a + be * b
            if Pv @ Pv <= cap:
                census.add(canon(tuple(int(x) for x in Pv))); cnt += 1
    summary.append({"basis": P["basis"], "gram": G, "p0": best[1], "margin": best[0], "delta": dl, "cap": cap,
                    "count": cnt})
    print(f"plane {P['basis']}: Gram {G}, p0 {best[1]} margin {best[0]:.4f} -> delta {dl}, cap |P|^2 <= {cap:.1f}, "
          f"{cnt} (alpha,beta)", flush=True)
print(f"census: {len(census)} directions (up to sign), of which {len(census & open_dirs)} open", flush=True)
json.dump({"planes": summary, "census": sorted(census)}, open(f"../results/d4free/lean-census-774-s{SH}{os.environ.get('REV', '')}.json", "w"))
