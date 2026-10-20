"""int_basis, shared by d4_lean_census.py and d4_emit_skel.py."""
import math
import numpy as np
import d4lib as L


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


