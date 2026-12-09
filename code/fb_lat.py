"""Few-balls programme, LATTICE TRACK: fewest balls on R^3 / Lambda over ALL lattices Lambda.

A table on R^3/Lambda with m balls = m congruent ellipsoids on R^3/Z^3 (linear map Lambda -> Z^3).
Lower bound 2 for every lattice is Heppes (1960): one ball per cell is a lattice packing, which
always has a free line.  So a 2-ball table on ANY lattice would settle the problem exactly.

State: basis B (columns; the torus is R^3 / B Z^3, det B = 1), centres Y in lattice coordinates,
radii r (Euclidean, in x = B y).  Inner optimiser: fb_slp.slp with fb_slp.BASIS = B (directions
are integer vectors in lattice coordinates).  Outer optimiser: a (1+1) evolution strategy on B,
LLL-reducing after every step so that the {-1,0,1}^3 neighbour offsets used for disjointness stay
valid.

    python3 -u code/fb_lat.py random --m 2 --starts 50
    python3 -u code/fb_lat.py delete --start results/fewballs/lat-fcc6.json
    python3 -u code/fb_lat.py random --equal --m 5 --starts 30      # Q4: equal radii
"""
import argparse
import json
import sys
import time

import numpy as np

import fb_slp  # noqa: E402

FAMILIES = {
    "sc": np.eye(3),
    "fcc": np.array([[0, .5, .5], [.5, 0, .5], [.5, .5, 0]]).T,
    "bcc": np.array([[-.5, .5, .5], [.5, -.5, .5], [.5, .5, -.5]]).T,
    "hex": np.array([[1, 0, 0], [.5, np.sqrt(3) / 2, 0], [0, 0, 1.0]]).T,
}


def normalise(B):
    return B / abs(np.linalg.det(B)) ** (1 / 3)


def lll(B, delta=0.99):
    """LLL-reduce the columns of B.  Returns (B', U) with B' = B U, U unimodular."""
    B = B.copy()
    n = B.shape[1]
    U = np.eye(n)
    k = 1
    while k < n:
        Q, _ = np.linalg.qr(B)
        for j in range(k - 1, -1, -1):
            Bs = B.copy()
            # Gram-Schmidt coefficients
            G = np.zeros((n, n))
            bs = np.zeros_like(B)
            for i in range(n):
                v = B[:, i].copy()
                for t in range(i):
                    G[i, t] = B[:, i] @ bs[:, t] / (bs[:, t] @ bs[:, t])
                    v -= G[i, t] * bs[:, t]
                bs[:, i] = v
            q = round(G[k, j])
            if q:
                B[:, k] -= q * B[:, j]
                U[:, k] -= q * U[:, j]
        bs = np.zeros_like(B)
        mu = np.zeros((n, n))
        for i in range(n):
            v = B[:, i].copy()
            for t in range(i):
                mu[i, t] = B[:, i] @ bs[:, t] / (bs[:, t] @ bs[:, t])
                v -= mu[i, t] * bs[:, t]
            bs[:, i] = v
        if bs[:, k] @ bs[:, k] >= (delta - mu[k, k - 1] ** 2) * (bs[:, k - 1] @ bs[:, k - 1]):
            k += 1
        else:
            B[:, [k - 1, k]] = B[:, [k, k - 1]]
            U[:, [k - 1, k]] = U[:, [k, k - 1]]
            k = max(k - 1, 1)
    return B, np.round(U)


def make_disjoint(Y, r, rmin=0.005):
    if fb_slp.RTIE:                                   # equal radii: shrink all to the closest pair
        for _ in range(50):
            pg = fb_slp.pair_gaps(Y, r, window=2e-5)
            if not pg:
                break
            r[:] = max(rmin, r[0] + min(min(g for g, *_ in pg), 0) / 2 - 1e-5)
        return r
    for _ in range(300):
        pg = fb_slp.pair_gaps(Y, r, window=2e-5)
        if not pg:
            break
        for gap, i, j, _u in pg:
            r[i] = max(rmin, r[i] + min(gap, 0) / 2 - 1e-5)
            r[j] = max(rmin, r[j] + min(gap, 0) / 2 - 1e-5)
    return r


def inner(B, Y, r, maxn2, iters):
    fb_slp.BASIS = B
    dirs = [fb_slp.Dir(p) for p in fb_slp.primitive_dirs(maxn2)]
    r = make_disjoint(Y, r.copy())
    Y2, r2, worst, ok = fb_slp.slp(Y, r, dirs, log=None, iters=iters, target=0.05)
    return worst, Y2 % 1, r2


def es(B, Y, r, args, rng, tag, ckpt=None):
    B = normalise(B)
    best, Y, r = inner(B, Y, r, args.maxn2, args.iters)
    sigma = args.sigma
    t0 = time.time()
    for it in range(args.outer):
        Bp = normalise(B @ (np.eye(3) + sigma * rng.normal(size=(3, 3))))
        Bp, U = lll(Bp)
        Yp = (Y @ np.linalg.inv(U).T) % 1              # y' = U^{-1} y  (rows)
        w, Y2, r2 = inner(Bp, Yp, r, args.maxn2, args.iters)
        if w < best:
            B, Y, r, best = Bp, Y2, r2, w
            sigma = min(sigma * 1.5, 0.2)
            if ckpt:
                ckpt(B, Y, r, best, it)
        else:
            sigma = max(sigma * 0.85, 1e-4)
        if it % 5 == 0:
            print(f"    [{time.time()-t0:.0f}s] outer {it}: worst {best:+.4e} sigma {sigma:.1e}", flush=True)
        if best < -2e-4:
            break
    return best, B, Y, r


def save(path, B, Y, r, note):
    json.dump({"name": note, "basis_columns": B.T.tolist(), "centres_lattice": Y.tolist(),
               "radii": r.tolist()}, open(path, "w"), indent=1)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["random", "delete", "polish"])
    ap.add_argument("--m", type=int, default=2)
    ap.add_argument("--starts", type=int, default=20)
    ap.add_argument("--start", default=None)
    ap.add_argument("--family", default="any")
    ap.add_argument("--maxn2", type=int, default=6)
    ap.add_argument("--iters", type=int, default=80)
    ap.add_argument("--outer", type=int, default=60)
    ap.add_argument("--sigma", type=float, default=0.05)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--tag", default="lat")
    ap.add_argument("--only", type=int, default=-1,
                    help="replay the rng draws of starts < ONLY (same --outer for those) and run only start ONLY")
    ap.add_argument("--outer_only", type=int, default=0, help="outer steps for the --only start (default --outer)")
    ap.add_argument("--equal", action="store_true", help="equal radii (Q4): fb_slp.RTIE ties every radius move")
    ap.add_argument("--saveall", action="store_true", help="save the best state of every start")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    fb_slp.RTIE = args.equal
    results = []
    if args.mode == "random":
        for st in range(args.starts):
            fam = args.family if args.family != "any" else rng.choice(list(FAMILIES))
            B = FAMILIES[fam] @ (np.eye(3) + 0.1 * rng.normal(size=(3, 3)))
            B, _ = lll(normalise(B))
            Y = rng.random((args.m, 3))
            r = rng.uniform(0.2, 0.5, args.m)
            if args.equal:
                r[:] = r[0]
            if 0 <= args.only and st < args.only:          # replay: consume exactly the ES draws of this start
                for _ in range(args.outer):
                    rng.normal(size=(3, 3))
                continue
            print(f"[start {st}] m={args.m} family {fam}", flush=True)
            if st == args.only and args.outer_only:
                args.outer = args.outer_only
            ck = None
            if st == args.only:
                ck = lambda B_, Y_, r_, b_, it_: save(f"results/fewballs/lat-{args.tag}-m{args.m}-s{st}-ckpt.json",
                                                      B_, Y_, r_, f"fb_lat {args.tag} start {st} outer {it_} float worst {b_:.3e}")
            best, B2, Y2, r2 = es(B, Y, r, args, rng, args.tag, ckpt=ck)
            if args.saveall or st == args.only:
                save(f"results/fewballs/lat-{args.tag}-m{args.m}-s{st}-best.json", B2, Y2, r2,
                     f"fb_lat {args.tag} m={args.m} start {st} float worst {best:.3e}")
            print(f"  -> best worst-hole {best:+.4e}", flush=True)
            results.append(best)
            if best < 0:
                out = f"results/fewballs/lat-{args.tag}-m{args.m}-s{st}.json"
                save(out, B2, Y2, r2, f"fb_lat {args.tag} m={args.m} float worst {best:.3e}")
                print(f"  CANDIDATE (float) saved {out}", flush=True)
            if st == args.only:
                break
        print(f"summary m={args.m}: best {min(results):+.4e}; all {sorted(round(x, 4) for x in results)}")
    elif args.mode == "polish":
        cfg = json.load(open(args.start))
        B0 = np.array(cfg["basis_columns"]).T
        Y0 = np.array(cfg["centres_lattice"])
        r0 = np.array(cfg["radii"])
        ck = lambda B_, Y_, r_, b_, it_: save(f"results/fewballs/lat-{args.tag}-polish-ckpt.json", B_, Y_, r_,
                                              f"fb_lat polish {args.tag} outer {it_} float worst {b_:.3e}")
        print(f"[polish] {args.start}: {cfg['name']}", flush=True)
        best, B2, Y2, r2 = es(B0, Y0, r0, args, rng, args.tag, ckpt=ck)
        print(f"  -> best worst-hole {best:+.4e}", flush=True)
        if best < 0:
            out = f"results/fewballs/lat-{args.tag}-polish-m{len(r0)}.json"
            save(out, B2, Y2, r2, f"fb_lat polish {args.tag} float worst {best:.3e}")
            print(f"  CANDIDATE (float) saved {out}", flush=True)
    else:
        cfg = json.load(open(args.start))
        B0 = np.array(cfg["basis_columns"]).T
        Y0 = np.array(cfg["centres_lattice"])
        r0 = np.array(cfg["radii"])
        m = len(r0)
        for k in rng.permutation(m):
            keep = [i for i in range(m) if i != k]
            print(f"[delete {k}] m={m-1}", flush=True)
            best, B2, Y2, r2 = es(B0, Y0[keep].copy(), r0[keep].copy(), args, rng, args.tag)
            print(f"  -> best worst-hole {best:+.4e}", flush=True)
            if best < 0:
                out = f"results/fewballs/lat-{args.tag}-m{m-1}-d{k}.json"
                save(out, B2, Y2, r2, f"fb_lat {args.tag} m={m-1} float worst {best:.3e}")
                print(f"  CANDIDATE (float) saved {out}", flush=True)
                break
