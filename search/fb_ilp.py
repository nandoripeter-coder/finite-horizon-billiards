"""Few-balls programme, approach A/B: EXACT minimum patch set over a candidate pool, by MILP with
lazy constraints, on a fixed base family.

Base: a fixed set of balls (default the FCC family at r_A = 707/2000).  The index set P is computed from the
base alone (fb_verify.index_set), so it does not move while patches are chosen.

Pool: centres on the grid (1/N)Z^3, each at the largest radius (denominator RD) that keeps it
clear of the base, times a few shrink factors.  Optionally items are ORBITS under a lattice
Lambda > Z^3 (--orbit fcc): then the table lives on R^3/Lambda and each orbit costs 1.

    min sum y_i   s.t.   for every witness x (direction p, uncovered by the base):
                              sum_{i covers x} y_i >= 1
                         y_i + y_j <= 1 for overlapping pool items   (added lazily)

Loop: solve; exact-check the chosen items for overlaps (add conflicts); exact-verify; on a failing
direction add the uncovered box centres as witnesses; repeat until PASS.  At PASS the MILP value
is optimal FOR THE POOL: every constraint added is a true requirement, so each relaxed optimum is
a lower bound, and the final one is attained.

    python3 -u code/fb_ilp.py --N 12 [--orbit fcc] [--shrink 1,0.8] [--tag X]
"""

import argparse
import itertools
import json
import math
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import LinearConstraint, milp, Bounds
from scipy.sparse import lil_matrix, csr_matrix

from certify import Plane, certify_direction  # noqa: E402
from fb_verify import check_disjoint, index_set, verify, save  # noqa: E402

R_A = F(707, 2000)
FCC = [(F(0), F(0), F(0)), (F(1, 2), F(1, 2), F(0)), (F(1, 2), F(0), F(1, 2)), (F(0), F(1, 2), F(1, 2))]
FCC_SHIFTS = [(F(0),) * 3, (F(1, 2), F(1, 2), F(0)), (F(1, 2), F(0), F(1, 2)), (F(0), F(1, 2), F(1, 2))]
BCC_SHIFTS = [(F(0),) * 3, (F(1, 2),) * 3]
ORBITS = {"none": [(F(0),) * 3], "fcc": FCC_SHIFTS, "bcc": BCC_SHIFTS,
          "c2": [(F(0),) * 3, (F(1, 2), F(1, 2), F(0))]}


def tdist2(a, b):
    """exact squared torus distance"""
    s = 0
    for x, y in zip(a, b):
        d = (x - y) % 1
        d = min(d, 1 - d)
        s += d * d
    return s


def floor_sqrt_frac(q, den):
    """largest k/den with (k/den)^2 <= q (q Fraction >= 0)"""
    k = math.isqrt(int(q * den * den))
    while F(k + 1, den) ** 2 <= q:
        k += 1
    while k > 0 and F(k, den) ** 2 > q:
        k -= 1
    return F(k, den)


def build_pool(base_C, base_R, N, shrinks, orbit, rmin, RD):
    shifts = ORBITS[orbit]
    items, seen = [], set()
    for ijk in itertools.product(range(N), repeat=3):
        c = tuple(F(v, N) for v in ijk)
        orb = tuple(sorted({tuple((c[t] + s[t]) % 1 for t in range(3)) for s in shifts}))
        if orb in seen:
            continue
        seen.add(orb)
        # clearance to the base: r < |c - b| - r_b for all base balls b
        clear = None
        for b, rb in zip(base_C, base_R):
            d = floor_sqrt_frac(tdist2(c, b), RD * 10) - rb
            clear = d if clear is None else min(clear, d)
        # self-overlap within the orbit
        for o in orb[1:]:
            d = floor_sqrt_frac(tdist2(orb[0], o), RD * 10) / 2
            clear = min(clear, d)
        rmax = F(math.floor(clear * RD) - 1, RD)
        rmax = min(rmax, F(1, 2) - F(1, RD))
        if rmax < rmin:
            continue
        for sh in shrinks:
            r = F(math.floor(rmax * sh * RD), RD)
            if r >= rmin:
                items.append((orb, r))
    # dedupe (shrinks can collide)
    return list(dict.fromkeys(items))


def plane_frame(p):
    pl = Plane(p)
    M = np.array([pl.u, pl.v, pl.p], float).T          # columns u, v, p
    Minv = np.linalg.inv(M)
    G = np.array([[float(pl.g11), float(pl.g12)], [float(pl.g12), float(pl.g22)]])
    return pl, Minv, G


def site_coords(Minv, pts):
    X = np.asarray(pts, float) @ Minv.T                  # rows (a, b, g)
    ab = X[:, :2]
    return ab - np.floor(ab)


OFF = np.array([(j, k) for j in (-2, -1, 0, 1, 2) for k in (-2, -1, 0, 1, 2)], float)


def covers(G, sites_ab, r, pts_ab, margin=1e-9):
    """bool matrix [n_pts, n_sites]: some translate of site covers the point (strict, margin)"""
    D = pts_ab[:, None, None, :] - (sites_ab[None, :, None, :] + OFF[None, None, :, :])
    q = np.einsum("...i,ij,...j->...", D, G, D)          # [pts, sites, 25]
    return (q.min(-1) < (np.asarray(r)[None, :] ** 2) * (1 - margin))


def base_witnesses(p, base_C, base_R, depth):
    pl = Plane(p)
    _, failures = certify_direction(pl, base_C, base_R, max_depth=depth, window=2)
    return [(float(a0 + a1) / 2, float(b0 + b1) / 2) for a0, a1, b0, b1 in failures]


def run(args):
    t0 = time.time()
    base_C, base_R = list(FCC), [R_A] * 4
    if args.base:
        with open(args.base) as f:
            cfg = json.load(f)
        base_C = [tuple(F(x) % 1 for x in b[:3]) for b in cfg["balls"]]
        base_R = [F(b[3]) for b in cfg["balls"]]
    shifts = ORBITS[args.orbit]
    base_lift_C, base_lift_R = [], []
    for c, r in zip(base_C, base_R):
        for s in shifts:
            q = tuple((c[t] + s[t]) % 1 for t in range(3))
            if q not in base_lift_C:
                base_lift_C.append(q); base_lift_R.append(r)
    base_C, base_R = base_lift_C, base_lift_R
    ix = index_set(base_C, base_R)
    assert ix, "base fails the k=2 hypothesis"
    rho, S, P = ix
    dirs = sorted(P, key=lambda p: sum(x * x for x in p))
    shrinks = [float(x) for x in args.shrink.split(",")]
    pool = build_pool(base_C, base_R, args.N, shrinks, args.orbit, F(args.rmin), args.RD)
    print(f"base {len(base_C)} balls (Z3 lift), rho={rho}, |P|={len(dirs)}; pool {len(pool)} items "
          f"(N={args.N}, orbit={args.orbit}, shrinks={shrinks})", flush=True)

    frames = {p: plane_frame(p) for p in dirs}
    item_pts = [np.array([[float(x) for x in c] for c in orb]) for orb, _ in pool]
    item_r = np.array([float(r) for _, r in pool])
    # flatten sites: site -> item
    site_item = np.concatenate([[k] * len(item_pts[k]) for k in range(len(pool))])
    site_xyz = np.concatenate(item_pts)
    site_r = item_r[site_item]

    # witnesses: points uncovered by the base
    wit = {}
    for p in dirs:
        w = base_witnesses(p, base_C, base_R, args.wdepth)
        if w:
            wit[p] = w
    print(f"directions needing patches: {len(wit)} / {len(dirs)}; "
          f"witnesses {sum(len(v) for v in wit.values())}  [{time.time()-t0:.0f}s]", flush=True)

    rows = []                                   # list of arrays of item indices (cover sets)

    def add_witnesses(p, pts):
        pl, Minv, G = frames[p]
        sab = site_coords(Minv, site_xyz)
        cov = covers(G, sab, site_r, np.array(pts))
        added = 0
        for w in range(len(pts)):
            its = np.unique(site_item[cov[w]])
            if len(its) == 0:
                print(f"    witness {pts[w]} in {p} is covered by NO pool item -- pool infeasible")
                return -1
            rows.append(its)
            added += 1
        return added

    for p, pts in wit.items():
        if add_witnesses(p, pts) < 0:
            return
    conflicts = set()

    def overlap(i, j):
        (oi, ri), (oj, rj) = pool[i], pool[j]
        return any(tdist2(a, b) <= (ri + rj) ** 2 for a in oi for b in oj)

    # float neighbour lists (conservative by 1e-9); exact disjointness is re-checked at the end
    nbr = [[] for _ in pool]
    reps = [np.array([[float(x) for x in c] for c in orb]) for orb, _ in pool]
    allp = np.concatenate(reps)
    owner = np.concatenate([[k] * len(reps[k]) for k in range(len(pool))])
    for i in range(len(pool)):
        D = reps[i][:, None, :] - allp[None, :, :]
        D -= np.round(D)
        dist = np.sqrt((D ** 2).sum(-1)).min(0)
        hit = np.unique(owner[dist <= item_r[i] + item_r[owner] + 1e-9])
        nbr[i] = [int(j) for j in hit if j > i]
    npairs = sum(len(x) for x in nbr)
    eager = npairs <= args.eager
    if eager:
        conflicts.update((i, j) for i in range(len(pool)) for j in nbr[i])
    print(f"overlapping pool pairs {npairs}: {'all added up front' if eager else 'added per chosen item'}",
          flush=True)
    it = 0
    best_lb = 0
    while True:
        it += 1
        n = len(pool)
        # dedupe rows
        keyset, R2 = set(), []
        for r in rows:
            k = tuple(r.tolist())
            if k not in keyset:
                keyset.add(k); R2.append(r)
        A = lil_matrix((len(R2) + len(conflicts), n))
        for k, r in enumerate(R2):
            A[k, r] = 1
        for k, (i, j) in enumerate(conflicts):
            A[len(R2) + k, i] = 1
            A[len(R2) + k, j] = 1
        lb = np.concatenate([np.ones(len(R2)), -np.inf * np.ones(len(conflicts))])
        ub = np.concatenate([np.inf * np.ones(len(R2)), np.ones(len(conflicts))])
        # tiny tie-break: prefer larger radii (more margin)
        cost = np.ones(n) - 1e-4 * item_r / item_r.max()
        res = milp(cost, constraints=LinearConstraint(csr_matrix(A), lb, ub),
                   integrality=np.ones(n), bounds=Bounds(0, 1),
                   options={"time_limit": args.tlim, "disp": False})
        if res.x is None:
            print(f"  it {it}: MILP infeasible/failed: {res.message}")
            return
        chosen = [i for i in range(n) if res.x[i] > 0.5]
        val = len(chosen)
        best_lb = max(best_lb, val) if res.status == 0 else best_lb
        # overlaps among chosen (exact)
        new_conf = [(i, j) for a, i in enumerate(chosen) for j in chosen[a + 1:]
                    if (i, j) not in conflicts and overlap(i, j)]
        if new_conf and not eager:
            for i in chosen:
                new_conf += [(min(i, j), max(i, j)) for j in range(len(pool))
                             if (j in nbr[i] or i in nbr[j]) and (min(i, j), max(i, j)) not in conflicts]
            new_conf = list(set(new_conf))
        if new_conf:
            conflicts.update(new_conf)
            print(f"  it {it}: {val} items, rows {len(R2)}, +{len(new_conf)} conflicts "
                  f"[{time.time()-t0:.0f}s]", flush=True)
            continue
        C = list(base_C) + [c for i in chosen for c in pool[i][0]]
        R = list(base_R) + [pool[i][1] for i in chosen for _ in pool[i][0]]
        ok, info = check_disjoint(C, R)
        assert ok, info
        # exact verification, all directions, collect every failure
        fails = []
        for p in dirs:
            from certify import certify_tree
            tree, _ = certify_tree(Plane(p), C, R, max_depth=16, window=2)
            if tree is None:
                fails.append(p)
        print(f"  it {it}: {val} items ({'optimal' if res.status == 0 else res.message}), rows {len(R2)}, "
              f"conflicts {len(conflicts)}, failing dirs {len(fails)} [{time.time()-t0:.0f}s]", flush=True)
        if not fails:
            count = len(base_C) // len(shifts) + val
            print(f"PASS: {count} balls on torus {args.orbit if args.orbit!='none' else 'Z3'} "
                  f"({len(C)} on the Z3 lift).  MILP {'OPTIMAL for this pool' if res.status == 0 else 'not proved optimal'}")
            out = f"results/fewballs/ilp-{args.tag}.json"
            save(out, C, R, name=f"fb_ilp {args.tag}", torus="Z3" if args.orbit == "none" else args.orbit,
                 count=count, extra={"milp_optimal": res.status == 0, "pool": len(pool), "N": args.N,
                                     "shrinks": shrinks, "chosen": [[[str(x) for x in pool[i][0][0]], str(pool[i][1])]
                                                                   for i in chosen]})
            print(f"saved {out}")
            v = verify(C, R, verbose=False)
            print(f"independent fb_verify: {v}")
            return
        for p in fails:
            pts = [tuple(x) for x in base_witnesses(p, C, R, args.wdepth + 2)]
            if not pts:
                pts = [tuple(x) for x in base_witnesses(p, C, R, 16)]
            if add_witnesses(p, pts[:400]) < 0:
                return


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=12)
    ap.add_argument("--orbit", default="none", choices=list(ORBITS))
    ap.add_argument("--shrink", default="1")
    ap.add_argument("--rmin", default="1/50")
    ap.add_argument("--RD", type=int, default=2000)
    ap.add_argument("--wdepth", type=int, default=8)
    ap.add_argument("--tlim", type=float, default=600)
    ap.add_argument("--base", default=None)
    ap.add_argument("--tag", default="run")
    ap.add_argument("--eager", type=int, default=300000)
    run(ap.parse_args())
