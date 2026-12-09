"""Convert a table on R^4 / D4 (fb_slp4L basis, det 1) into a table on R^4 / Z^4 with twice as many balls.

D4 is similar to D4* = Z^4 u (Z^4 + h), h = (1,1,1,1)/2.  Find four minimal vectors v1..v4 of the D4 basis B (in
lattice coordinates, forming a unimodular U) with v_i.v_j = 0 (i != j <= 3) and v_i.v4 = lam/2, lam = |v|^2;
then z -> U^{-1} z maps D4-lattice coordinates to coordinates in the D4* basis (e1, e2, e3, h), lengths scale by
1/sqrt(lam).  Each ball (y, r) becomes the two Z^4 balls x = W U^{-1} y and x + h (W = [e1 e2 e3 h]), radius
r/sqrt(lam).  Check: the worst power over the same physical directions must agree after scaling (by 1/lam).

    python3 code/d4_to_z4.py <d4 table .npz> [out.npz]
"""
import itertools
import sys

import numpy as np

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))


def find_U(B):
    G = B.T @ B
    vecs = [np.array(v) for v in itertools.product(range(-2, 3), repeat=4) if any(v)]
    n2 = np.array([v @ G @ v for v in vecs])
    lam = n2.min()
    mins = [v for v, a in zip(vecs, n2) if abs(a - lam) < 1e-9]
    for a, b, c in itertools.combinations(mins, 3):
        if abs(a @ G @ b) > 1e-9 or abs(a @ G @ c) > 1e-9 or abs(b @ G @ c) > 1e-9:
            continue
        for d in mins:
            if all(abs(x @ G @ d - lam / 2) < 1e-9 for x in (a, b, c)):
                U = np.array([a, b, c, d]).T
                if abs(round(np.linalg.det(U))) == 1:
                    return U, lam
    raise ValueError("no D4* frame found")


def convert(C, r, B):
    U, lam = find_U(B)
    W = np.array([[1, 0, 0, .5], [0, 1, 0, .5], [0, 0, 1, .5], [0, 0, 0, .5]])
    Z = (C @ np.linalg.inv(U).T) @ W.T            # D4* coordinates -> Z^4 coordinates
    h = np.full(4, 0.5)
    X = np.vstack([Z % 1, (Z + h) % 1])
    R = np.concatenate([r, r]) / np.sqrt(lam)
    return X, R, U, lam


if __name__ == "__main__":
    import fb_slp4 as F
    import fb_slp4L as FL
    z = np.load(sys.argv[1])
    C, r, B = z["C"], z["rad"], z["B"]
    X, R, U, lam = convert(C, r, B)
    print(f"{len(C)} D4 balls -> {len(X)} Z^4 balls; lam = {lam:.6f}; U =\n{U}")
    # consistency: same physical directions. A Z^4 direction q corresponds to D4 lattice direction U-coordinates.
    FL.use(B)
    W = np.array([[1, 0, 0, .5], [0, 1, 0, .5], [0, 0, 1, .5], [0, 0, 0, .5]])
    F.pairs = F.pairs  # Z^4 tools use the Euclidean metric
    worst_d4, worst_z4 = -9, -9
    for S in F.line_subs(4):
        q = np.array(S.vecs[0], float)
        p = U @ np.linalg.solve(W, q)              # the same physical direction in D4 lattice coordinates
        p = p / np.gcd.reduce(np.rint(np.abs(p)).astype(int)) if np.allclose(p, np.rint(p)) else None
        if p is None:
            continue
        SL = FL.SubL(np.rint(p).astype(int), B)
        a = SL.vertices(C, r)[0]
        b = S.vertices(X, R)[0]
        if len(a):
            worst_d4 = max(worst_d4, a.max())
        if len(b):
            worst_z4 = max(worst_z4, b.max())
    print(f"worst power over Z^4 directions |q|^2<=4: D4 side {worst_d4:+.6e} (scaled {worst_d4 / lam:+.6e}), "
          f"Z^4 side {worst_z4:+.6e}")
    if len(sys.argv) > 2:
        np.savez(sys.argv[2], C=X, rad=R, note=f"from {sys.argv[1]} via D4 ~ D4* > Z^4 (lam {lam})")
