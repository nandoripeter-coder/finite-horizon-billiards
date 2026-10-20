"""Equal radii, 4 balls: Lean-faithful certificate search (target Horizon.LBEq5).

Domain (after the Lean-proved reductions): c0 = 0, c1 in [0,1/2]^3 with c1x <= c1y <= c1z, c2, c3 in [0,1]^3 with
c2x <= c3x, and for every pair i != j and n in Z^3: |c1| <= |ci - cj + n|.  Radius r with 4 r^2 <= |c1|^2.

All numbers are integers at the common scale S = 2^K (a coordinate x is X = x S).  The certificate is a bisection
tree in DFS preorder; a node splits coordinate d (0..8 = c1x,c1y,c1z,c2x,..,c3z) at the exact midpoint.  Leaves:
  O                     order:  lo[0] > hi[1]  or  lo[1] > hi[2]
  S                     sym23:  lo[3] > hi[6]
  P i j n0 n1 n2        pair (i<j, (i,j) != (0,1)): sum_k max(a_k^2, b_k^2) < sum_k lo1_k^2, where
                        [a_k, b_k] = [lo_ik - hi_jk + n_k S, hi_ik - lo_jk + n_k S]     (c0 = 0 exactly)
  H p0 p1 p2 q0 q1 q2   hole: line q + t p.  For every ball i and j = 0,1,2 let [A,B] be the interval of
                        ((q - c_i) x p)_j over the box (q scaled by S), k = floor(A / S),
                        delta_j = min(A - kS, (k+1)S - B) if B <= (k+1)S else 0;
                        require 4 sum_j delta_j^2 >= |p|^2 sum_k hi1_k^2   for every ball i.
Soundness (to be proved in Lean): |p|^2 |w + t p|^2 >= |w x p|^2 (Lagrange), (n x p) is integral, so
|p|^2 |q + tp - c_i - n|^2 >= sum_j dist(((q - c_i) x p)_j, Z)^2 >= sum delta_j^2 >= |p|^2 |c1|^2/4 >= |p|^2 r^2.

    python3 -u code/fb_lbl.py OUT.tree SLICE      (SLICE = 0..7: c1z in [SLICE/16, (SLICE+1)/16])
Output lines (preorder): "N d" | "O" | "S" | "P i j n0 n1 n2" | "H p0 p1 p2 Q0 Q1 Q2" (Q = q S, integers).
"""
import itertools
import sys
import time

import numpy as np

from fb_eqslp import EDir  # noqa: E402

K = 40
S = 1 << K
QK = 24                                  # witnesses rounded to multiples of 2^-QK
DIRS = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
        (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
EDIRS = [EDir(p) for p in DIRS]
SPLITW = [2, 2, 2, 1, 1, 1, 1, 1, 1]
PAIRS = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def cross_rows(p):
    """rows R_j with (c x p)_j = R_j . c"""
    p0, p1, p2 = p
    return [(0, p2, -p1), (-p2, 0, p0), (p1, -p0, 0)]


CROSS = [cross_rows(p) for p in DIRS]


def ball_box(lo, hi, i):
    if i == 0:
        return (0, 0, 0), (0, 0, 0)
    return tuple(lo[3 * i - 3:3 * i]), tuple(hi[3 * i - 3:3 * i])


# ---------------- exact integer leaf tests (the Lean checker mirrors these) ----------------

def t_order(lo, hi):
    return lo[0] > hi[1] or lo[1] > hi[2]


def t_sym(lo, hi):
    return lo[3] > hi[6]


def t_pair(lo, hi, i, j, n):
    li, hi_i = ball_box(lo, hi, i)
    lj, hj = ball_box(lo, hi, j)
    tot = 0
    for k in range(3):
        a = li[k] - hj[k] + n[k] * S
        b = hi_i[k] - lj[k] + n[k] * S
        tot += max(a * a, b * b)
    return tot < lo[0] ** 2 + lo[1] ** 2 + lo[2] ** 2


def lin_range(row, l, h):
    a = sum(r * (l[k] if r >= 0 else h[k]) for k, r in enumerate(row))
    b = sum(r * (h[k] if r >= 0 else l[k]) for k, r in enumerate(row))
    return a, b


def t_hole(lo, hi, p, Q):
    need = (p[0] ** 2 + p[1] ** 2 + p[2] ** 2) * (hi[0] ** 2 + hi[1] ** 2 + hi[2] ** 2)
    rows = cross_rows(p)
    for i in range(4):
        l, h = ball_box(lo, hi, i)
        tot = 0
        for row in rows:
            qa = sum(r * x for r, x in zip(row, Q))
            ca, cb = lin_range(row, l, h)             # range of row . c
            A, B = qa - cb, qa - ca                   # range of row . (q - c)
            k = A // S
            if B <= (k + 1) * S:
                d = min(A - k * S, (k + 1) * S - B)
                tot += d * d
        if 4 * tot < need:
            return False
    return True


# ---------------- search ----------------

def find_leaf(lo, hi):
    if t_order(lo, hi):
        return "O"
    if t_sym(lo, hi):
        return "S"
    mid = [(a + b) / 2 / S for a, b in zip(lo, hi)]
    C = np.array([[0, 0, 0], mid[0:3], mid[3:6], mid[6:9]], float)
    for i, j in PAIRS:
        d = C[i] - C[j]
        n = tuple(int(-round(x)) for x in d)
        if t_pair(lo, hi, i, j, n):
            return f"P {i} {j} {n[0]} {n[1]} {n[2]}"
    n1hi2 = sum((x / S) ** 2 for x in hi[:3])
    cands = []
    for k, ed in enumerate(EDIRS):
        R, _, _, O = ed.triangles(C % 1.0)
        if len(R):
            for t in np.argsort(-R)[:3]:
                cands.append((-R[t], k, O[t] @ ed.Linv.T))
    cands.sort(key=lambda z: z[0])
    for negR, k, ab in cands:
        if negR * negR < n1hi2 / 4 * 0.98:
            break
        ed = EDIRS[k]
        from certify import Plane
        pl = PLANES[k]
        q = ab[0] * np.array(pl.u, float) + ab[1] * np.array(pl.v, float)
        Q = tuple(int(round(x * (1 << QK))) << (K - QK) for x in q)
        if t_hole(lo, hi, DIRS[k], Q):
            p = DIRS[k]
            return f"H {p[0]} {p[1]} {p[2]} {Q[0]} {Q[1]} {Q[2]}"
    return None


from certify import Plane  # noqa: E402
PLANES = [Plane(p) for p in DIRS]


def split_coord(lo, hi):
    w = [(b - a) * s for a, b, s in zip(lo, hi, SPLITW)]
    return max(range(9), key=lambda t: w[t])


def forced_child(lo, hi, ch):
    d = split_coord(lo, hi)
    m = (lo[d] + hi[d]) // 2
    lo, hi = list(lo), list(hi)
    if ch == "L":
        hi[d] = m
    else:
        lo[d] = m
    return lo, hi


def main():
    out, sl = sys.argv[1], int(sys.argv[2])
    path = sys.argv[3] if len(sys.argv) > 3 else ""
    # root of the global tree: c1 in [0,1/2]^3, c2, c3 in [0,1]^3; the slice is the subtree reached by three
    # forced splits of coordinate 2 (c1z) -- the emitter adds those three nodes.
    lo = [0, 0, sl * S // 16] + [0] * 6
    hi = [S // 2, S // 2, (sl + 1) * S // 16] + [S] * 6
    for ch in path:                          # forced splits (same rule); lbl_assemble.py rebuilds them
        lo, hi = forced_child(lo, hi, ch)
    f = open(out, "w")
    t0 = time.time(); n = 0; nleaf = 0; maxdepth = 0
    stack = [(lo, hi, 0)]
    vol0 = 1.0; closed = 0.0
    while stack:
        lo, hi, dep = stack.pop()
        n += 1
        leaf = find_leaf(lo, hi)
        if leaf:
            f.write(leaf + "\n"); nleaf += 1
            closed += 2.0 ** (-dep)
        else:
            d = split_coord(lo, hi)
            if hi[d] - lo[d] < S >> 20:
                print("STUCK box (too small):", [x / S for x in lo], [x / S for x in hi], flush=True)
                f.write("X\n"); f.flush()
                continue
            m = (lo[d] + hi[d]) // 2
            f.write(f"N {d}\n")
            h1 = list(hi); h1[d] = m
            l2 = list(lo); l2[d] = m
            stack.append((l2, hi, dep + 1)); stack.append((lo, h1, dep + 1))
            maxdepth = max(maxdepth, dep + 1)
        if n % 20000 == 0:
            print(f"[{time.time()-t0:.0f}s] {n} nodes, {nleaf} leaves, stack {len(stack)}, closed {closed:.4f}",
                  flush=True)
    f.close()
    print(f"DONE slice {sl}: {n} nodes, {nleaf} leaves, max depth {maxdepth} [{time.time()-t0:.0f}s]", flush=True)


if __name__ == "__main__":
    main()
