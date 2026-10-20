"""Any radii, at most 3 balls: Lean-faithful certificate search (target Horizon.LB4).

Domain (after the Lean-proved reductions): c0 = 0, c1 in [0,1/2]^3 sorted, c2 in [0,1]^3, radii r0, r1, r2 in
[0,1/2] with r0 >= r1 >= r2 >= 0.  Disjointness is assumed only between balls of POSITIVE radius:
  0 < r_i, 0 < r_j, i != j  =>  (r_i + r_j)^2 <= |c_i - c_j + n|^2   for all n in Z^3.
Coordinates (scale S = 2^40): 0..2 = c1, 3..5 = c2, 6..8 = r0, r1, r2.  Leaves:
  O                     lo[0] > hi[1] or lo[1] > hi[2]                    (c1 not sorted)
  R                     lo[7] > hi[6] or lo[8] > hi[7]                    (radii not ordered)
  P i j n0 n1 n2        lo[6+i] > 0, lo[6+j] > 0 and  sum_k maxsq(..) < (lo[6+i] + lo[6+j])^2
  H p0 p1 p2 Q0 Q1 Q2   for every ball i: |p|^2 maxsq(lo[6+i], hi[6+i]) <= sum_j delta_j^2
                        (delta_j as in fb_lbl.py, from ((q - c_i) x p)_j over the box)
    python3 -u code/fb_lb4l.py OUT.tree SLICE [PATH]     (SLICE 0..7: c1z in [SLICE/16, (SLICE+1)/16])
"""
import itertools
import sys
import time

import numpy as np

from certify import Plane  # noqa: E402

K = 40
S = 1 << K
QK = 24
DIRS = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
        (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
PLANES = [Plane(p) for p in DIRS]
SPLITW = [2, 2, 2, 1, 1, 1, 2, 2, 2]
GRID = 24
_g = (np.arange(GRID) + 0.5) / GRID
_A, _B = np.meshgrid(_g, _g, indexing="ij")
GPTS = np.stack([_A.ravel(), _B.ravel()], 1)
SHIFTS = np.array(list(itertools.product((-1, 0, 1), repeat=2)), float)
_gf = (np.arange(96) + 0.5) / 96
_AF, _BF = np.meshgrid(_gf, _gf, indexing="ij")
GPTS_FINE = np.stack([_AF.ravel(), _BF.ravel()], 1)
LOCAL = np.array(list(itertools.product(range(-4, 5), repeat=2)), float)
PLANE_MG = [(np.linalg.inv(np.array([pl.u, pl.v, pl.p], float).T)[:2],
             np.array([[float(pl.g11), float(pl.g12)], [float(pl.g12), float(pl.g22)]])) for pl in PLANES]


def cross_rows(p):
    p0, p1, p2 = p
    return [(0, p2, -p1), (-p2, 0, p0), (p1, -p0, 0)]


def ball_box(lo, hi, i):
    if i == 0:
        return (0, 0, 0), (0, 0, 0)
    return tuple(lo[3 * i - 3:3 * i]), tuple(hi[3 * i - 3:3 * i])


def maxsq(a, b):
    return max(a * a, b * b)


def t_order(lo, hi):
    return lo[0] > hi[1] or lo[1] > hi[2]


def t_rord(lo, hi):
    return lo[7] > hi[6] or lo[8] > hi[7]


def t_pair(lo, hi, i, j, n):
    ri, rj = lo[6 + i], lo[6 + j]
    if ri <= 0 or rj <= 0:
        return False
    li, hi_i = ball_box(lo, hi, i)
    lj, hj = ball_box(lo, hi, j)
    tot = 0
    for k in range(3):
        a = li[k] - hj[k] + n[k] * S
        b = hi_i[k] - lj[k] + n[k] * S
        tot += maxsq(a, b)
    return tot < (ri + rj) ** 2


def lin_range(row, l, h):
    a = sum(r * (l[k] if r >= 0 else h[k]) for k, r in enumerate(row))
    b = sum(r * (h[k] if r >= 0 else l[k]) for k, r in enumerate(row))
    return a, b


def t_hole(lo, hi, p, Q):
    pp = p[0] ** 2 + p[1] ** 2 + p[2] ** 2
    rows = cross_rows(p)
    for i in range(3):
        need = pp * maxsq(lo[6 + i], hi[6 + i])
        if need == 0:
            continue
        l, h = ball_box(lo, hi, i)
        tot = 0
        for row in rows:
            qa = sum(r * x for r, x in zip(row, Q))
            ca, cb = lin_range(row, l, h)
            A, B = qa - cb, qa - ca
            k = A // S
            if B <= (k + 1) * S:
                d = min(A - k * S, (k + 1) * S - B)
                tot += d * d
        if tot < need:
            return False
    return True


def find_leaf(lo, hi):
    if t_order(lo, hi):
        return "O"
    if t_rord(lo, hi):
        return "R"
    mid = [(a + b) / 2 / S for a, b in zip(lo, hi)]
    C = np.array([[0, 0, 0], mid[0:3], mid[3:6]], float)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = C[i] - C[j]
        n = tuple(int(-round(x)) for x in d)
        if t_pair(lo, hi, i, j, n):
            return f"P {i} {j} {n[0]} {n[1]} {n[2]}"
    rhi = np.array([hi[6], hi[7], hi[8]], float) / S
    leaf = hole_search(lo, hi, C, rhi, GPTS)
    if leaf:
        return leaf
    if max(hi[k] - lo[k] for k in range(6)) < S // 32:      # fine witnesses only where they can close a leaf
        return hole_search(lo, hi, C, rhi, GPTS_FINE)
    return None


def clearance(C, rhi, k, pts):
    pl = PLANES[k]
    M, G = PLANE_MG[k]
    P2 = (C @ M.T) % 1.0
    D = pts[:, None, None, :] - P2[None, :, None, :] - SHIFTS[None, None, :, :]
    q = np.einsum("...i,ij,...j->...", D, G, D).min(2)
    return (np.sqrt(q) - rhi[None, :]).min(1)


def hole_search(lo, hi, C, rhi, grid):
    best = []
    for k in range(len(PLANES)):
        clr = clearance(C, rhi, k, grid)
        for t in np.argsort(-clr)[:2]:
            ab = grid[t]; c0 = clr[t]
            # local refinement around the grid point
            for h in (1 / 96, 1 / 384, 1 / 1536):
                loc = ab[None, :] + LOCAL * h
                cl = clearance(C, rhi, k, loc)
                j = int(np.argmax(cl))
                if cl[j] > c0:
                    ab, c0 = loc[j], cl[j]
            best.append((-c0, k, ab % 1.0))
    best.sort(key=lambda z: z[0])
    for negc, k, ab in best[:6]:
        if negc > 0:
            break
        pl = PLANES[k]
        q = ab[0] * np.array(pl.u, float) + ab[1] * np.array(pl.v, float)
        Q = tuple(int(round(x * (1 << QK))) << (K - QK) for x in q)
        if t_hole(lo, hi, DIRS[k], Q):
            p = DIRS[k]
            return f"H {p[0]} {p[1]} {p[2]} {Q[0]} {Q[1]} {Q[2]}"
    return None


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


def slice_root(sl):
    lo = [0, 0, sl * S // 16] + [0] * 3 + [0] * 3
    hi = [S // 2, S // 2, (sl + 1) * S // 16] + [S] * 3 + [S // 2] * 3
    return lo, hi


def main():
    out, sl = sys.argv[1], int(sys.argv[2])
    path = sys.argv[3] if len(sys.argv) > 3 else ""
    lo, hi = slice_root(sl)
    for ch in path:
        lo, hi = forced_child(lo, hi, ch)
    f = open(out, "w")
    t0 = time.time(); n = 0; nleaf = 0; maxdepth = 0; closed = 0.0
    stack = [(lo, hi, 0)]
    while stack:
        lo, hi, dep = stack.pop()
        n += 1
        leaf = find_leaf(lo, hi)
        if leaf:
            f.write(leaf + "\n"); nleaf += 1; closed += 2.0 ** (-dep)
        else:
            d = split_coord(lo, hi)
            if hi[d] - lo[d] < S >> 22:
                print("STUCK box:", [x / S for x in lo], [x / S for x in hi], flush=True)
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
    print(f"DONE slice {sl}{path}: {n} nodes, {nleaf} leaves, max depth {maxdepth} [{time.time()-t0:.0f}s]",
          flush=True)


if __name__ == "__main__":
    main()
