"""d=4 LNS with an exact-witness MILP repair (D4*+6 tables).

Destroy: drop every fill ball (r < 0.1) within torus distance RHO of a random point x.
Repair : witnesses = centres of the open boxes the exact certifier reports for the 72 open directions on the
         destroyed table (OPEN_COLLECT); pool = removed balls + fill balls of all certified tables near x + grid
         candidates (1/48 grid near x, radius = largest k/10000 < RCAP fitting the kept table); MILP = fewest pool balls
         meeting every witness line, pairwise disjoint. Re-certify exactly; failing directions add their open boxes
         as witnesses; re-solve (<= REP times). Accept iff all 72 certify and the count is <= the current one.
usage: d4_lnsmilp.py <start.npz> <tag> <iterations> [rho=0.15] [seed=1]
"""
import glob
import itertools
import os
import sys
import time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
from scipy.spatial import cKDTree

os.environ.setdefault("OPEN_COLLECT", "1")
os.environ.setdefault("OPEN_MAX", "3000")
os.environ.setdefault("BOXES", "3e5")
os.environ["OPEN_ABORT"] = "0"
import d4lib as L  # noqa: E402
from certify4d import certify, reduced_basis  # noqa: E402

src, tag, ITS = sys.argv[1], sys.argv[2], int(sys.argv[3])
RHO = float(sys.argv[4]) if len(sys.argv) > 4 else 0.15
rng = np.random.default_rng(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
RCAP, GAP, REP, TL = 0.0999, 2e-4, 12, 300
R = "../results"
IMG = np.array(list(itertools.product((-1, 0, 1), repeat=4)), float)

dirs = []
for rep in [(0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 3)]:
    for g in L.signed_perms(4):
        v = tuple(int(x) for x in np.array(g) @ np.array(rep))
        v = max(v, tuple(-x for x in v))
        if v not in dirs:
            dirs.append(v)
assert len(dirs) == 72
PROJ = {p: reduced_basis(p)[:2] for p in dirs}          # W (4x3 integer), Q (4x3 orthonormal)

# global pool of fill balls from every certified D4*+6 table
gp = {}
for f in glob.glob(f"{R}/d4-local-s6*-r*.npz") + glob.glob(f"{R}/d4-local-lns*.npz"):
    z = np.load(f)
    for c, r in zip(np.rint(z["C"] * 96).astype(int) % 96, np.rint(z["rad"] * 10000).astype(int)):
        if r < 1000:
            gp[tuple(c)] = max(gp.get(tuple(c), 0), int(r))
GPC = np.array(list(gp.keys()), float) / 96
GPR = np.array(list(gp.values()), float) / 10000
print(f"global pool {len(GPC)} fill balls", flush=True)


def tdist(A, x):
    d = A - x; d -= np.round(d)
    return np.sqrt((d * d).sum(-1))


def save(path, C, Rr):
    np.savez(path, C=C, rad=Rr)


def opens_of(path, p, depth=None):
    r = certify(path, p, depth or int(os.environ.get("WDEPTH", "10")))
    if r["ok"]:
        return []
    W = np.array(PROJ[p][0], float)
    return [((np.array(v, float) + 0.5) / 2 ** d) @ W.T for d, v in (r.get("opens") or [])[:int(os.environ["OPEN_MAX"])]]


def covers(p, X, C, Rr):
    W, Q = PROJ[p]
    Q = np.array(Q, float)
    Y = X @ Q
    imgs = (C[:, None, :] + IMG[None]).reshape(-1, 4) @ Q
    own = np.repeat(np.arange(len(C)), len(IMG))
    t = cKDTree(imgs)
    out = []
    for w, nb in enumerate(t.query_ball_point(Y, Rr.max())):
        if nb:
            nb = np.array(nb)
            d = np.linalg.norm(imgs[nb] - Y[w], axis=1)
            out.extend((w, b) for b in set(own[nb][d < Rr[own[nb]]].tolist()))
    return out


def certify_all(path):
    bad = []
    os.environ["OPEN_ABORT"], os.environ["OPEN_COLLECT"], os.environ["BOXES"] = "1", "0", "2e6"
    for p in dirs:
        if not certify(path, p, 24)["ok"]:
            bad.append(p)
    os.environ["OPEN_ABORT"], os.environ["OPEN_COLLECT"], os.environ["BOXES"] = "0", "1", "3e5"
    return bad


z = np.load(src); C0, R0 = z["C"] % 1, z["rad"]
n0 = len(C0)
print(f"start {src}: {n0} balls; rho {RHO}", flush=True)
for it in range(1, ITS + 1):
    t0 = time.time()
    x = rng.random(4)
    drop = (R0 < 0.1) & (tdist(C0, x) < RHO)
    KC, KR = C0[~drop], R0[~drop]
    tmp = f"{R}/d4-{tag}-tmp.npz"
    save(tmp, KC, KR)
    wit = {p: [X for X in opens_of(tmp, p) if not covers(p, np.array([X]), KC, KR)] for p in dirs}
    nw = sum(len(v) for v in wit.values())
    # pool: removed + global pool near x + grid candidates near x, all fitting the kept table
    cand_c = [C0[drop]]
    near = tdist(GPC, x) < RHO + 0.03
    cand_c.append(GPC[near])
    g = np.arange(48) / 48
    off = np.array(list(itertools.product(range(-int(RHO * 48) - 1, int(RHO * 48) + 2), repeat=4))) / 48
    G = (np.round(x * 48) / 48 + off) % 1.0
    G = G[tdist(G, x) < RHO + 0.02]
    if len(G) > 6000:
        G = G[rng.choice(len(G), 6000, replace=False)]
    cand_c.append(G)
    PC = np.unique(np.round(np.vstack(cand_c) * 96).astype(int) % 96, axis=0).astype(float) / 96
    fit = L.clearance_many(PC, KC, KR) - GAP
    PR = np.minimum(np.floor(fit * 10000) / 10000, RCAP)
    ok = PR >= 0.02
    PC, PR = PC[ok], PR[ok]
    tree = cKDTree(PC, boxsize=1.0)
    conf = [(i, j) for i, j in tree.query_pairs(2 * RCAP + GAP)
            if tdist(PC[i:i + 1], PC[j])[0] < PR[i] + PR[j] + GAP]
    best, wd = None, 10
    for rep in range(REP):
        rows, cols, nrow, dead = [], [], 0, 0
        for p in dirs:
            X = np.array(wit[p]) if len(wit[p]) else np.zeros((0, 4))
            if not len(X):
                continue
            byw = {}
            for w, b in covers(p, X, PC, PR):
                byw.setdefault(w, []).append(b)
            for w in range(len(X)):
                bs = byw.get(w)
                if not bs:
                    dead += 1
                    continue
                rows.extend([nrow] * len(bs)); cols.extend(bs); nrow += 1
        if dead:
            print(f"  it {it} rep {rep}: {dead} witnesses no pool ball reaches -> abandon", flush=True)
            break
        cons = [LinearConstraint(coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(nrow, len(PC))).tocsr(), lb=1)]
        if conf:
            ci = np.array(conf)
            cons.append(LinearConstraint(coo_matrix((np.ones(2 * len(ci)), (np.repeat(np.arange(len(ci)), 2),
                                                     ci.ravel())), shape=(len(ci), len(PC))).tocsr(), ub=1))
        res = milp(np.ones(len(PC)), constraints=cons, integrality=np.ones(len(PC)), bounds=Bounds(0, 1),
                   options={"time_limit": TL})
        if res.x is None:
            print(f"  it {it} rep {rep}: MILP failed ({res.message})", flush=True)
            break
        sel = np.nonzero(res.x > 0.5)[0]
        NC, NR = np.vstack([KC, PC[sel]]), np.concatenate([KR, PR[sel]])
        if len(NC) > n0:
            print(f"  it {it} rep {rep}: MILP needs {len(sel)} (removed {drop.sum()}) -> {len(NC)} > {n0}, stop", flush=True)
            break
        cand = f"{R}/d4-{tag}-cand.npz"
        save(cand, NC, NR)
        assert L.min_gap(NC, NR) > 0
        newo = 0
        for p in dirs:
            o = [X for X in opens_of(cand, p, wd) if not covers(p, np.array([X]), NC, NR)]
            if o:
                wit[p] = list(wit[p]) + o
                newo += len(o)
        if newo == 0:
            bad = certify_all(cand)
            if not bad:
                best = (NC, NR, len(sel))
                break
            if wd >= 22:
                print(f"  it {it} rep {rep}: {len(NC)} balls, strict fails on {bad[:3]} even at depth 22", flush=True)
                break
            wd = min(wd + 4, 22)              # sub-resolution slivers: collect witnesses deeper
            for p in bad:
                o = [X for X in opens_of(cand, p, wd) if not covers(p, np.array([X]), NC, NR)]
                wit[p] = list(wit[p]) + o
                newo += len(o)
            print(f"  it {it} rep {rep}: {len(NC)} balls, strict fails on {len(bad)} dirs -> depth {wd}, {newo} witnesses", flush=True)
            if newo == 0:
                break
            continue
        print(f"  it {it} rep {rep}: {len(NC)} balls, {newo} new open boxes -> re-solve", flush=True)
    if best is None:
        print(f"### it {it}: no repair ({drop.sum()} removed, {nw} witnesses) [{time.time() - t0:.0f}s]", flush=True)
        continue
    NC, NR, k = best
    out = f"{R}/d4-local-{tag}-{it}.npz"
    save(out, NC, NR)
    bad = certify_all(out)
    if bad:
        print(f"### it {it}: final certify failed on {bad[:3]} -- reject", flush=True)
        continue
    print(f"### it {it}: ACCEPT {n0} -> {len(NC)} ({out}, certified; removed {drop.sum()}, MILP {k}) "
          f"[{time.time() - t0:.0f}s]", flush=True)
    C0, R0, n0 = NC % 1, NR, len(NC)
