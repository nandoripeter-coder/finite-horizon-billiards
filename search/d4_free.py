"""Free small-m search for finite-horizon tables on T^4 = R^4/Z^4 (unequal radii), the d = 3 recipe in d = 4.

Random disjoint start (random centres, radii = 0.49 x half the nearest-neighbour torus distance, capped 0.45),
max-objective SLP on power-diagram vertices of the projections (fb_slp4.slp) against the primitive line
directions |p|^2 <= R2, growth of the direction set (any direction with |p|^2 <= R2X that has a hole is added),
basin-hopping kicks; deletion chains from a feasible table.  TILE3 (27 tiles) inside the loop; every reported
number is re-evaluated with the full 5^q tiling.

    TILE3=1 python3 -u code/d4_free.py random --m 40 --starts 10 --seed 1
    TILE3=1 python3 -u code/d4_free.py delete --start results/d4free/<f>.npz
"""
import argparse
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fb_slp4 as F  # noqa: E402

OUT = "results/d4free"


def torus_nn(C):
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)
    d = np.sqrt((D ** 2).sum(-1))
    np.fill_diagonal(d, 1.0)
    return np.minimum(d.min(1), 1.0)


def inflate(C, r, rng, cap=0.45, sweeps=6):
    """grow radii greedily (random order) until each ball touches a neighbour or reaches cap (scalar or per ball);
    radii that overlap are first shrunk (so this also repairs a kicked, overlapping state)"""
    m = len(C)
    D = C[:, None, :] - C[None, :, :]
    D -= np.round(D)
    d = np.sqrt((D ** 2).sum(-1)) + np.eye(m) * 9
    d = np.minimum(d, 1.0)                              # a ball must also miss its own translates: r <= 1/2
    cap = np.broadcast_to(np.asarray(cap, float), (m,))
    r = np.minimum(r, cap).copy()
    for _ in range(50):                                  # repair overlaps: shrink the larger ball of the worst pair
        over = d - r[:, None] - r[None, :]
        if over.min() >= 2e-4:
            break
        i, j = np.unravel_index(over.argmin(), over.shape)
        k = i if r[i] >= r[j] else j
        r[k] = max(r[k] + over[i, j] - 2e-4, 0.0)
    for _ in range(sweeps):
        for i in rng.permutation(m):
            r[i] = max(min(cap[i], (d[i] - r).min() - 2e-4, 0.5 - 1e-4), 0.0)
    return r


def start(m, rng):
    C = rng.random((m, 4))
    r = np.zeros(m)
    return C, inflate(C, r, rng)


def evaluate(C, r, subs):
    w = -9.0
    for S in subs:
        pi = S.vertices(C, r)[0]
        if len(pi):
            w = max(w, float(pi.max()))
    return w


def run(C, r, args, rng, log=print):
    subs = F.line_subs(args.r2)
    have = {S.vecs[0] for S in subs}
    frozen = np.zeros(len(C), bool)
    best = None
    for k in range(args.kicks + 1):
        if k and best is not None:
            C = (best[0] + rng.normal(0, args.kick, best[0].shape)) % 1
            r = inflate(C, best[1] * (1 - args.kick), rng, cap=0.45)
            log(f"  kick {k}/{args.kicks} from {best[2]:+.4e}")
        for rnd in range(args.rounds):
            t0 = time.time()
            C, r, worst, gap = F.slp(C, r, subs, frozen, iters=args.iters, tau=0.02, GAP=2e-5, window=0.03,
                                     log=None, target=-1e-3, cap=args.cap, weighted=False)
            # grow: longer directions with holes
            new = []
            grow_ok = worst < args.grow_at
            for S in (F.line_subs(args.r2x, int(args.r2) + 1) if grow_ok else []):
                if S.vecs[0] in have:
                    continue
                pi = S.vertices(C, r)[0]
                if len(pi) and pi.max() > max(-2e-3, 0.5 * worst):
                    new.append(S)
            for S in new:
                have.add(S.vecs[0])
            subs += new
            log(f"    [{time.time()-t0:.0f}s] round {rnd}: worst pi {worst:+.4e} gap {gap:+.1e} over {len(subs)} dirs;"
                f" {len(new)} new", flush=True)
            if not new and grow_ok:
                break
        if gap > 1e-5 and (best is None or worst < best[2]):
            best = (C.copy(), r.copy(), worst)
        if best is not None and best[2] < -1e-3:
            break
    return best


def deepest_holes(C, r, subs, k):
    """the k deepest power vertices, at most one per direction: (pi, S, v)"""
    out = []
    for S in subs:
        pi, vs, *_ = S.vertices(C, r)
        if len(pi):
            t = int(np.argmax(pi))
            out.append((float(pi[t]), S, vs[t]))
    out.sort(key=lambda z: -z[0])
    return [z for z in out if z[0] > 0][:k]


def clearance(C, r, X):
    """min_i (torus distance from each row of X to ball i) - r_i"""
    D = X[:, None, :] - C[None, :, :]
    D -= np.round(D)
    return (np.sqrt((D ** 2).sum(-1)) - r[None, :]).min(1)


def lift_and_insert(C, r, S, v, rng):
    """a hole vertex v of the projection along S is a free line x0 + t p; put a ball at its point of largest
    clearance, radius 0.98 x clearance (capped 0.45)"""
    p = np.array(S.vecs[0], float)
    x0 = S.E.T @ v
    ts = np.linspace(0, 1, 400, endpoint=False)
    X = (x0[None, :] + ts[:, None] * p[None, :]) % 1
    cl = clearance(C, r, X)
    j = int(np.argmax(cl))
    if cl[j] <= 1e-4:
        return C, r, 0.0
    rn = min(0.98 * cl[j], 0.45)
    return np.vstack([C, X[j]]), np.append(r, rn), rn


def grow(C, r, args, rng, log=print):
    subs = F.line_subs(args.r2)
    for cyc in range(args.cycles):
        C, r, worst, gap = F.slp(C, r, subs, np.zeros(len(C), bool), iters=args.iters, tau=0.02, GAP=2e-5,
                                 window=0.03, log=None, target=-1e-3, cap=args.cap, weighted=False)
        log(f"  cycle {cyc}: m={len(C)} worst pi {worst:+.4e} gap {gap:+.1e}", flush=True)
        save(f"{OUT}/{args.tag}-grow-s{args.seed}.npz", C, r, f"d4_free grow cycle {cyc} m={len(C)} worst {worst:+.4e}")
        if worst < -1e-3:
            log(f"  -> base directions CLOSED at m={len(C)}  CANDIDATE (float, |p|^2 <= {args.r2})", flush=True)
            return C, r, worst
        added = []
        for pi, S, v in deepest_holes(C, r, subs, args.add):
            C, r, rn = lift_and_insert(C, r, S, v, rng)
            if rn > 0:
                added.append(f"{S.vecs[0]}:{rn:.3f}")
        log(f"    inserted {len(added)}: {' '.join(added)}", flush=True)
    return C, r, worst


def save(path, C, r, note):
    os.makedirs(OUT, exist_ok=True)
    np.savez(path, C=C, rad=r, note=note)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["random", "delete", "grow"])
    ap.add_argument("--m", type=int, default=40)
    ap.add_argument("--starts", type=int, default=10)
    ap.add_argument("--start", default=None)
    ap.add_argument("--r2", type=float, default=6)
    ap.add_argument("--r2x", type=float, default=14)
    ap.add_argument("--iters", type=int, default=60)
    ap.add_argument("--rounds", type=int, default=4)
    ap.add_argument("--kicks", type=int, default=3)
    ap.add_argument("--kick", type=float, default=0.03)
    ap.add_argument("--cap", type=int, default=30, help="tracked vertices per direction")
    ap.add_argument("--grow_at", type=float, default=0.01, help="add longer directions once worst < this")
    ap.add_argument("--cycles", type=int, default=60)
    ap.add_argument("--add", type=int, default=4, help="balls inserted per grow cycle")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--tag", default="free")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    if args.mode == "grow":
        if args.start:
            z = np.load(args.start); C, r = z["C"], z["rad"]
        else:
            C, r = start(args.m, rng)
        print(f"[grow] start m={len(C)}", flush=True)
        grow(C, r, args, rng)
        return
    if args.mode == "random":
        res = []
        for st in range(args.starts):
            C, r = start(args.m, rng)
            print(f"[start {st}] m={args.m} radii {r.min():.3f}-{r.max():.3f}", flush=True)
            best = run(C, r, args, rng)
            if best is None:
                print("  -> no feasible (gap) state", flush=True); continue
            C, r, w = best
            path = f"{OUT}/{args.tag}-m{args.m}-s{args.seed}-{st}.npz"
            save(path, C, r, f"d4_free random m={args.m} worst {w:+.4e}")
            print(f"  -> worst pi {w:+.4e}  saved {path}" + ("  CANDIDATE (float)" if w < 0 else ""), flush=True)
            res.append(w)
        print(f"summary m={args.m}: best {min(res) if res else None}; all {sorted(round(x, 4) for x in res)}")
    else:
        z = np.load(args.start)
        C0, r0 = z["C"], z["rad"]
        m0 = len(r0)
        order = np.argsort(r0)                         # try the smallest balls first
        for k in order:
            keep = [i for i in range(m0) if i != k]
            print(f"[delete {k}] r={r0[k]:.4f} -> m={m0 - 1}", flush=True)
            best = run(C0[keep].copy(), r0[keep].copy(), args, rng)
            if best is None:
                continue
            C, r, w = best
            print(f"  -> worst pi {w:+.4e}" + ("  CANDIDATE (float)" if w < 0 else ""), flush=True)
            if w < 0:
                path = f"{OUT}/{args.tag}-m{m0 - 1}-d{k}.npz"
                save(path, C, r, f"d4_free delete {k} from {args.start} worst {w:+.4e}")
                print(f"  saved {path}; continue the chain from it", flush=True)
                break


if __name__ == "__main__":
    main()
