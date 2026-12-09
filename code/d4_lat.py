"""Free small-m search on a GENERAL 4-D lattice (fixed shape B, det 1), via fb_slp4L + the d4_free recipe.
Metric-aware start (inflate), SLP (fb_slp4.slp in lattice coordinates), grow by insertion on free lines.

    TILE3=1 python3 -u code/d4_lat.py --lattice D4 --m 6 --starts 8 --seed 1
    TILE3=1 python3 -u code/d4_lat.py --lattice D4 --grow --m 4 --add 2 --cycles 30
"""
import argparse
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fb_slp4 as F  # noqa: E402
import fb_slp4L as FL  # noqa: E402

OFF4 = np.array(list(itertools.product((-1, 0, 1), repeat=4)), float)
OUT = "results/d4free"


def dist_matrix(C, B):
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)
    best = np.full(D.shape[:2], 9.0)
    for o in OFF4:
        best = np.minimum(best, np.sqrt((((D + o) @ B.T) ** 2).sum(-1)))
    return best


def inflate(C, r, B, rng, cap):
    m = len(C)
    d = dist_matrix(C, B)
    np.fill_diagonal(d, 2 * cap + 1)                       # self-translates: covered by cap = lambda1/2
    r = np.minimum(r, cap).copy()
    for _ in range(80):
        over = d - r[:, None] - r[None, :]
        if over.min() >= 2e-4:
            break
        i, j = np.unravel_index(over.argmin(), over.shape)
        k = i if r[i] >= r[j] else j
        r[k] = max(r[k] + over[i, j] - 2e-4, 0.0)
    for _ in range(6):
        for i in rng.permutation(m):
            r[i] = max(min(cap, (d[i] - r).min() - 2e-4), 0.0)
    return r


def clearance(C, r, B, X):
    D = X[:, None, :] - C[None, :, :]
    D -= np.round(D)
    best = np.full(D.shape[:2], 9.0)
    for o in OFF4:
        best = np.minimum(best, np.sqrt((((D + o) @ B.T) ** 2).sum(-1)))
    return (best - r[None, :]).min(1)


def insert(C, r, B, S, v, cap):
    """hole vertex v of S (physical projected coords) -> free line; ball at its point of largest clearance"""
    p = np.array(S.vecs[0], float)
    x0 = np.linalg.solve(B, S.E.T @ v)                     # lattice coordinates of a point on the line
    ts = np.linspace(0, 1, 400, endpoint=False)
    X = (x0[None, :] + ts[:, None] * p[None, :]) % 1
    cl = clearance(C, r, B, X)
    j = int(np.argmax(cl))
    if cl[j] <= 1e-4:
        return C, r, 0.0
    rn = min(0.98 * cl[j], cap)
    return np.vstack([C, X[j]]), np.append(r, rn), rn


def worst_all(C, r, subs):
    return max((float(S.vertices(C, r)[0].max()) for S in subs if len(S.vertices(C, r)[0])), default=-9.0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lattice", default="D4")
    ap.add_argument("--m", type=int, default=6)
    ap.add_argument("--starts", type=int, default=8)
    ap.add_argument("--r2", type=float, default=6)
    ap.add_argument("--iters", type=int, default=80)
    ap.add_argument("--kicks", type=int, default=3)
    ap.add_argument("--kick", type=float, default=0.03)
    ap.add_argument("--grow", action="store_true")
    ap.add_argument("--add", type=int, default=2)
    ap.add_argument("--cycles", type=int, default=40)
    ap.add_argument("--cap0", type=float, default=0.4, help="radius cap of the inflated start")
    ap.add_argument("--r2max", type=float, default=18)
    ap.add_argument("--start", default=None)
    ap.add_argument("--rmax", type=float, default=0.0, help="optional radius cap below lambda1/2")
    ap.add_argument("--l1", type=int, default=0, help="L1 (total positive power) iterations before each max-SLP")
    ap.add_argument("--greedy", type=int, default=0, help="greedy insertion over the K deepest free lines")
    ap.add_argument("--close", type=float, default=1e-3, help="closed when worst pi < -close")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--tag", default="lat")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    B = FL.lattices()[args.lattice]
    cap = FL.use(B)
    if args.rmax:
        cap = min(cap, args.rmax); F.RMAX = cap
    subs = FL.line_subs_L(B, args.r2)
    print(f"[{args.lattice}] lambda1/2 = {cap:.4f}; {len(subs)} directions |Bp|^2 <= {args.r2}", flush=True)
    os.makedirs(OUT, exist_ok=True)

    def polish(C, r):
        return F.slp(C, r, subs, np.zeros(len(C), bool), iters=args.iters, tau=0.02, GAP=2e-5, window=0.03,
                     log=None, target=-1e-3, cap=30, weighted=False)

    res = []
    for st in range(args.starts):
        if args.start:
            z = np.load(args.start); C, r = z["C"], z["rad"]
        else:
            C = rng.random((args.m, 4))
            r = inflate(C, np.zeros(args.m), B, rng, min(cap, args.cap0))
        cur_r2 = args.r2
        best = None
        if args.grow:
            for cyc in range(args.cycles):
                if args.l1:
                    C, r, tot = FL.slp_l1_sparse(C, r, subs, iters=args.l1, tau=0.01, log=None)
                    print(f"  [start {st}] cycle {cyc}: L1 total positive power {tot:.4e}", flush=True)
                C, r, w, g = polish(C, r)
                print(f"  [start {st}] cycle {cyc}: m={len(C)} worst pi {w:+.4e} gap {g:+.1e}", flush=True)
                np.savez(f"{OUT}/{args.tag}-{args.lattice}-grow-s{args.seed}-{st}.npz", C=C, rad=r, B=B,
                         note=f"{args.lattice} grow m={len(C)} worst {w:+.4e}")
                if w < -args.close:
                    # closed on the current set: extend to longer directions, keep growing until R2MAX is closed
                    if cur_r2 >= args.r2max:
                        print(f"  -> CANDIDATE (float, |Bp|^2 <= {cur_r2}) m={len(C)}", flush=True)
                        np.savez(f"{OUT}/{args.tag}-{args.lattice}-CAND-m{len(C)}.npz", C=C, rad=r, B=B,
                                 note=f"{args.lattice} m={len(C)} closed |Bp|^2<={cur_r2} worst {w:+.4e}")
                        break
                    cur_r2 = min(cur_r2 + 4, args.r2max)
                    subs[:] = FL.line_subs_L(B, cur_r2)
                    print(f"  closed -> extending to |Bp|^2 <= {cur_r2}: {len(subs)} directions", flush=True)
                    continue
                if args.greedy:
                    C, r, info = insert_greedy(C, r, B, subs, cap, args.add, K=args.greedy)
                    print(f"    greedy insert: {info}", flush=True)
                    continue
                holes = []
                for S in subs:
                    pi, vs, *_ = S.vertices(C, r)
                    if len(pi):
                        t = int(np.argmax(pi)); holes.append((pi[t], S, vs[t]))
                holes.sort(key=lambda z: -z[0])
                for pi, S, v in holes[:args.add]:
                    C, r, rn = insert(C, r, B, S, v, cap)
            res.append(w)
            continue
        for k in range(args.kicks + 1):
            if k:
                C = (best[0] + rng.normal(0, args.kick, best[0].shape)) % 1
                r = inflate(C, best[1] * (1 - args.kick), B, rng, cap)
            C, r, w, g = polish(C, r)
            if g > 1e-5 and (best is None or w < best[2]):
                best = (C.copy(), r.copy(), w)
        C, r, w = best
        np.savez(f"{OUT}/{args.tag}-{args.lattice}-m{args.m}-s{args.seed}-{st}.npz", C=C, rad=r, B=B,
                 note=f"{args.lattice} m={args.m} worst {w:+.4e}")
        print(f"  -> [start {st}] m={args.m} worst pi {w:+.4e}  radii {np.round(np.sort(r)[::-1], 3).tolist()}"
              + ("  CANDIDATE (float)" if w < 0 else ""), flush=True)
        res.append(w)
    print(f"summary {args.lattice} m={args.m}: best {min(res):+.4e}; all {sorted(round(x, 4) for x in res)}", flush=True)



def hole_lines(C, r, subs, B):
    """all positive power vertices as free lines: (x0 in lattice coords, p, pi)"""
    X0, P, W = [], [], []
    for S in subs:
        pi, vs, *_ = S.vertices(C, r)
        for t in np.where(pi > 0)[0]:
            X0.append(np.linalg.solve(B, S.E.T @ vs[t])); P.append(S.vecs[0]); W.append(pi[t])
    return np.array(X0), np.array(P, float), np.array(W)


def line_dist(c, X0, P, B):
    """metric distance from point c (lattice coords) to each line x0 + t p (+ lattice translates)"""
    D = c[None, :] - X0
    D -= np.round(D)
    Pp = P @ B.T
    pn2 = (Pp ** 2).sum(1)
    best = np.full(len(X0), 9.0)
    for o in OFF4:
        V = (D + o) @ B.T
        d2 = (V ** 2).sum(1) - (V * Pp).sum(1) ** 2 / pn2
        best = np.minimum(best, d2)
    return np.sqrt(np.maximum(best, 0))


def insert_greedy(C, r, B, subs, cap, n_add, K=300, rng=None):
    """candidate balls on the K deepest free lines (point of largest clearance on each); greedily add the one
    whose ball meets the most hole lines (weighted by pi), discard covered holes, keep candidates disjoint"""
    X0, P, W = hole_lines(C, r, subs, B)
    if len(W) == 0:
        return C, r, []
    order = np.argsort(-W)[:K]
    cands = []
    ts = np.linspace(0, 1, 200, endpoint=False)
    for k in order:
        X = (X0[k][None, :] + ts[:, None] * P[k][None, :]) % 1
        cl = clearance(C, r, B, X)
        j = int(np.argmax(cl))
        if cl[j] > 1e-4:
            rho = min(0.98 * cl[j], cap)
            cands.append((X[j], rho, line_dist(X[j], X0, P, B) < rho))
    alive = np.ones(len(W), bool)
    added = []
    for _ in range(n_add):
        best, bi = 0.0, -1
        for i, (c, rho, cov) in enumerate(cands):
            s = W[cov & alive].sum()
            if s > best:
                best, bi = s, i
        if bi < 0:
            break
        c, rho, cov = cands.pop(bi)
        # disjoint from the chosen ones (clearance was computed before they were added)
        if added:
            Cn = np.array([a[0] for a in added]); rn = np.array([a[1] for a in added])
            cl = clearance(Cn, rn, B, c[None, :])[0]
            rho = min(rho, 0.98 * cl)
            if rho <= 1e-3:
                continue
            cov = line_dist(c, X0, P, B) < rho
        added.append((c, rho, int((cov & alive).sum())))
        alive &= ~cov
    for c, rho, _n in added:
        C = np.vstack([C, c]); r = np.append(r, rho)
    return C, r, [(round(rho, 3), n) for _c, rho, n in added]



def prune(C, r, B, subs, margin=1e-5, passes=3, polish=None, log=print):
    """remove balls (smallest first) whose removal keeps every direction of subs closed (worst < -margin);
    between passes optionally polish (callable (C, r) -> (C, r, worst, gap)) to regain margin"""
    for ps in range(passes):
        removed = 0
        order = list(np.argsort(r))
        keep = np.ones(len(r), bool)
        for i in order:
            keep[i] = False
            Ck, rk = C[keep], r[keep]
            w = -9.0
            for S in subs:                              # early exit at the first direction that opens
                pi = S.vertices(Ck, rk)[0]
                if len(pi) and pi.max() > w:
                    w = float(pi.max())
                    if w >= -margin:
                        break
            if w < -margin:
                removed += 1
            else:
                keep[i] = True
        C, r = C[keep], r[keep]
        log(f"  prune pass {ps}: removed {removed}, m={len(C)}", flush=True)
        if polish is not None:
            C, r, w, g = polish(C, r)
            log(f"  polish: worst {w:+.4e} gap {g:+.1e}", flush=True)
        if removed == 0:
            break
    return C, r


if __name__ == "__main__":
    main()
