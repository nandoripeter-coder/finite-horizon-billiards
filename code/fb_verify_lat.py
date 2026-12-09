"""Exact end-to-end verifier for a ball table on a GENERAL lattice torus R^3/Lambda (Q3/Q4), in lattice coordinates.

Lambda = B Z^3 is given only through its Gram matrix G = B^T B (rational, positive definite; B itself may be
irrational).  Centres y_i are rational vectors in lattice coordinates (x = B y), radii r_i are rational lengths.
Every quantity below is a rational function of G, y, r -- no square root is ever taken.

The criterion is foundations.md section 4 / Corollary 4.3 with Z^3 replaced by Lambda (our internal notes):
  * directions: primitive p in Z^3 (lattice coords), physical w = B p, |w|^2 = p^T G p;
  * normals: primitive q in Z^3 = coordinates of the DUAL lattice Lambda* (n = B^{-T} q), |n|^2 = q^T G^{-1} q;
  * heights t_i = <x_i, n> = y_i . q  (metric-free), G_q = maxgap/|n|;
  * |n| <= CT/rho  (Theorem A' with lambda_1(Lambda* cap w^perp));
  * cap inside the plane q^perp:  |w|^2 (rho^2 - G_q^2/4) <= |n|^2 det(G) / 4   (Lemma 4.2 with
    covol(Lambda cap n^perp) = |n| det Lambda, det Lambda^2 = det G).
For G = I this is literally enumerate_exact.direction_set_exact; tested on that and on fcc6 as 6 balls on FCC.

Disjointness: (dy + k)^T G (dy + k) > (r_i + r_j)^2 for all integer k in a box that provably contains every
k with |B(dy + k)| <= r_i + r_j  (|coordinate_t| <= |x| sqrt((G^-1)_tt)).

Covering: certify.certify_tree on a GPlane: Plane's (u, v) with the plane Gram taken in the G metric and
Gauss-reduced in it (coords are metric-free).  The certificate is sound for any basis: every leaf is an exact
four-corner containment and the quadtree tiles the cell; a bad basis can only make it FAIL.

input json: {"name", "gram": [[str x3] x3], "balls": [[y1, y2, y3, r], ...]}  (strings are fractions)
    python3 -u code/fb_verify_lat.py table.json [--depth 22] [--window 3]
"""
import argparse
import json
import sys
import time
from fractions import Fraction as F
from math import gcd, isqrt

from certify import Plane, certify_tree  # noqa: E402
from enumerate_exact import kernel_basis, maxgap_exact  # noqa: E402

CT2 = F(7, 12)


def mat_inv3(G):
    a, b, c = G[0]; d, e, f = G[1]; g, h, i = G[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    adj = [[e * i - f * h, c * h - b * i, b * f - c * e],
           [f * g - d * i, a * i - c * g, c * d - a * f],
           [d * h - e * g, b * g - a * h, a * e - b * d]]
    return [[adj[r][s] / det for s in range(3)] for r in range(3)], det


def qf(M, x, y=None):
    y = x if y is None else y
    return sum(x[r] * M[r][s] * y[s] for r in range(3) for s in range(3))


class GPlane(Plane):
    """Plane(p) with the plane Gram in the G metric, (u, v) Gauss-reduced in that metric."""

    def __init__(self, p, G):
        super().__init__(p)
        self.G = G
        pp = qf(G, self.p)

        def ip(a, b):
            return qf(G, a, b) - qf(G, a, self.p) * qf(G, b, self.p) / pp

        u, v = list(self.u), list(self.v)
        while True:                                   # Gauss reduction (integer, exact)
            if ip(u, u) > ip(v, v):
                u, v = v, u
            q = round(ip(u, v) / ip(u, u))
            if q == 0:
                break
            v = [v[t] - q * u[t] for t in range(3)]
        self.u, self.v = tuple(u), tuple(v)
        self.g11, self.g12, self.g22 = ip(u, u), ip(u, v), ip(v, v)


def primitive_dual_normals(H, rho):
    """primitive q (up to sign) with q^T H q <= CT^2/rho^2, H = G^-1.  |q_t| <= sqrt(bound * G_tt)."""
    bound = CT2 / (rho * rho)
    out = []
    Ginv_of_H, _ = mat_inv3(H)                        # = G
    N = [isqrt(int(bound * Ginv_of_H[t][t])) + 1 for t in range(3)]
    for a in range(0, N[0] + 1):
        for b in range(-N[1], N[1] + 1):
            for c in range(-N[2], N[2] + 1):
                if (a, b, c) == (0, 0, 0) or (a == 0 and (b < 0 or (b == 0 and c < 0))):
                    continue
                if gcd(gcd(abs(a), abs(b)), abs(c)) != 1:
                    continue
                if qf(H, (a, b, c)) <= bound:
                    out.append((a, b, c))
    return out


def primitive_in_plane_G(q, G, cap2):
    """primitive p (up to sign) with p.q = 0 and p^T G p <= cap2, via a G-reduced basis of the kernel."""
    u, v = [list(x) for x in kernel_basis(q)]
    while True:
        if qf(G, u) > qf(G, v):
            u, v = v, u
        k = round(qf(G, u, v) / qf(G, u))
        if k == 0:
            break
        v = [v[t] - k * u[t] for t in range(3)]
    g11, g22 = qf(G, u), qf(G, v)
    amax = isqrt(int(F(4, 3) * cap2 / g11)) + 1        # reduced basis: |a|^2 g11 <= (4/3)|x|^2
    bmax = isqrt(int(F(4, 3) * cap2 / g22)) + 1
    out = []
    for a in range(-amax, amax + 1):
        for b in range(-bmax, bmax + 1):
            p = tuple(a * u[t] + b * v[t] for t in range(3))
            if p == (0, 0, 0) or p[0] < 0 or (p[0] == 0 and (p[1] < 0 or (p[1] == 0 and p[2] < 0))):
                continue
            if gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2])) != 1:
                continue
            if qf(G, p) <= cap2:
                out.append(p)
    return out


def direction_set_lat(C_big, rho, G, verbose=True):
    H, detG = mat_inv3(G)
    detG = F(detG)
    ns = primitive_dual_normals(H, rho)
    rho2 = rho * rho
    P, bad = set(), []
    for q in ns:
        nn = qf(H, q)
        mg = maxgap_exact(C_big, q)
        Gq2 = mg * mg / nn
        if Gq2 >= 4 * rho2:
            bad.append((q, mg))
            continue
        cap2 = nn * detG / 4 / (rho2 - Gq2 / 4)
        P.update(primitive_in_plane_G(q, G, cap2))
    if verbose:
        print(f"    dual normals |n| <= CT/rho: {len(ns)}; k=2 hypothesis "
              f"{'HOLDS' if not bad else 'FAILS at ' + str(bad[:3])}; |P| = {len(P)}", flush=True)
    return P, bad


def check_disjoint_lat(C, R, G):
    H, _ = mat_inv3(G)
    worst = None
    for i in range(len(C)):
        for j in range(i, len(C)):
            s = R[i] + R[j]
            rr = s * s
            N = [isqrt(int(rr * H[t][t]) + 1) + 2 for t in range(3)]
            d = [(C[i][t] - C[j][t]) - ((C[i][t] - C[j][t]).numerator // (C[i][t] - C[j][t]).denominator)
                 for t in range(3)]
            for a in range(-N[0], N[0] + 1):
                for b in range(-N[1], N[1] + 1):
                    for c in range(-N[2], N[2] + 1):
                        x = (d[0] + a, d[1] + b, d[2] + c)
                        if i == j and x == (0, 0, 0):
                            continue
                        d2 = qf(G, x)
                        if d2 <= rr:
                            return False, (i, j, x, d2, rr)
                        if worst is None or d2 - rr < worst[0]:
                            worst = (d2 - rr, i, j, x)
    return True, worst


def load_lat(path):
    cfg = json.load(open(path))
    G = [[F(x) for x in row] for row in cfg["gram"]]
    C = [tuple(F(x) % 1 for x in b[:3]) for b in cfg["balls"]]
    R = [F(b[3]) for b in cfg["balls"]]
    return cfg, G, C, R


def verify_lat(G, C, R, depth=22, window=3, verbose=True, stop_at_first=True):
    t0 = time.time()
    assert all(G[a][b] == G[b][a] for a in range(3) for b in range(3)), "G not symmetric"
    _, detG = mat_inv3(G)
    assert G[0][0] > 0 and G[0][0] * G[1][1] - G[0][1] ** 2 > 0 and detG > 0, "G not positive definite"
    ok, info = check_disjoint_lat(C, R, G)
    if not ok:
        if verbose:
            print(f"DISJOINTNESS FAIL: {info}")
        return {"pass": False, "reason": "overlap", "info": str(info)}
    if verbose:
        print(f"[1] disjoint; tightest slack (squared) {float(info[0]):.3e} pair {info[1:3]}", flush=True)
    for rho in sorted(set(R), reverse=True):
        S = [c for c, r in zip(C, R) if r >= rho]
        P, bad = direction_set_lat(S, rho, G, verbose=verbose)
        if not bad:
            break
    else:
        return {"pass": False, "reason": "k2"}
    dirs = sorted(P, key=lambda p: qf(G, p))
    if verbose:
        print(f"[2] rho={rho} ({float(rho):.6f}), |S|={len(S)}, {len(dirs)} directions to certify", flush=True)
    total, fails = 0, []
    for p in dirs:
        tree, n = certify_tree(GPlane(p, G), C, R, max_depth=depth, window=window)
        if tree is None:
            fails.append(p)
            if verbose:
                print(f"    FAIL p={p}", flush=True)
            if stop_at_first:
                break
        else:
            total += n
    res = {"pass": not fails, "n_dirs": len(dirs), "leaves": total, "rho": str(rho),
           "fails": [list(p) for p in fails], "secs": round(time.time() - t0, 1)}
    if verbose:
        print(f"[3] {'PASS' if not fails else 'FAIL'}: {res}", flush=True)
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("table")
    ap.add_argument("--depth", type=int, default=22)
    ap.add_argument("--window", type=int, default=3)
    ap.add_argument("--all", action="store_true", help="do not stop at the first failing direction")
    a = ap.parse_args()
    cfg, G, C, R = load_lat(a.table)
    print(cfg.get("name", a.table), flush=True)
    verify_lat(G, C, R, depth=a.depth, window=a.window, stop_at_first=not a.all)
