"""Per-ball exact pruning of a d=4 table by LOCAL REPAIR of the covering certificates.

Only the 72 directions of the orbits (0,0,0,1),(0,0,1,1),(1,1,1,1),(0,1,1,2) need the patch balls (the 32-ball
skeleton certifies every other direction by itself), so a table containing the skeleton is
finite-horizon iff these 72 projected cells are covered. Each is certified here explicitly (no symmetry assumed) by
an octree whose leaves are dyadic boxes, each strictly inside one ball image (8 corner tests in integers, as in
certify4d.py). To delete ball b, only the leaves owned by b are re-covered, by subdivision with the remaining balls;
all other leaves are untouched and still valid. If every such leaf is re-covered, the deletion is committed.

The final table is re-certified from scratch by certify4d.certify on all 72 directions (independent of this
file's bookkeeping) before any claim.

usage: d4_local_prune.py <table.npz> <tag> [order=use|radius|<seed>] [k=8]
"""
import itertools
import os
import sys
import time
import numpy as np

SKEL_R = float(os.environ.get("SKEL_R", "0.1"))   # skeleton = balls of radius >= SKEL_R (fillers stay below)
from scipy.spatial import cKDTree
from certify4d import reduced_basis, DEN, RDEN, CHILD

src, tag = sys.argv[1], sys.argv[2]
ORDER = sys.argv[3] if len(sys.argv) > 3 else "use"
K = int(sys.argv[4]) if len(sys.argv) > 4 else 8
MAXDEPTH, BUDGET = 26, float(os.environ.get("BOXES", "2e5"))
REPS = [(0, 0, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1), (0, 1, 1, 2)]
if os.environ.get("REPS"):                     # the open orbits of another skeleton, e.g. "0,0,0,1;0,0,1,1"
    REPS = [tuple(int(x) for x in s.split(",")) for s in os.environ["REPS"].split(";")]
KIDS = np.array(CHILD, dtype=np.int64)


def all_dirs():
    out = set()
    for rep in REPS:
        for perm in itertools.permutations(rep):
            for sg in itertools.product((1, -1), repeat=4):
                v = tuple(a * b for a, b in zip(perm, sg))
                first = next(x for x in v if x)
                out.add(v if first > 0 else tuple(-x for x in v))
    return sorted(out, key=lambda v: (sum(x * x for x in v), v))


z = np.load(src)
C, rad = z["C"], z["rad"]
if "use" in z.files:                                   # a d4_prune_cert pass file: keep the balls its leaves used
    keep = (z["use"] > 0) | (rad >= SKEL_R)
    C, rad = C[keep], rad[keep]
ci = np.rint(C * DEN).astype(np.int64)
mi = np.floor(rad * RDEN + 1e-9).astype(np.int64)
assert np.abs(C * DEN - ci).max() < 1e-6 and np.abs(rad * RDEN - mi).max() < 1e-6
alive = np.ones(len(C), bool)


class Geo:
    """per-direction geometry (reduced basis, ball images, k-d trees); rebuilt on demand, LRU-cached -- holding all 72
    at once was OOM-killed at 2.5 GB on 8976 balls (125 images x 72 directions)"""

    def __init__(self, p):
        W, Q, B = reduced_basis(p)
        self.B = B
        self.Wl = [[int(W[r, c]) for c in range(3)] for r in range(4)]
        sc = (C @ Q) @ np.linalg.inv(B).T
        base = np.floor(sc)
        R = int(os.environ.get("IMG", "1"))    # lifts m in {-R..R}^3; fewer lifts = fewer proposals, never unsound
        ms = np.array(list(itertools.product(range(-R, R + 1), repeat=3)))
        Py = (((sc - base)[:, None, :] + ms[None]).reshape(-1, 3)) @ B.T
        self.owner = np.repeat(np.arange(len(C)), len(ms))
        self.mlift = (-base[:, None, :] + ms[None]).astype(np.int64).reshape(-1, 3)
        radl = rad[self.owner]
        self.trees = [(r, idx, cKDTree(Py[idx])) for r, idx in
                      [(r, np.nonzero(radl == r)[0]) for r in np.unique(radl)]]


_cache = {}


def geo(p):
    if p in _cache:
        _cache[p] = _cache.pop(p)                # move to most-recent
    else:
        if len(_cache) >= int(os.environ.get("GEO_CACHE", "72")):
            _cache.pop(next(iter(_cache)))
        _cache[p] = Geo(p)
    return _cache[p]


class DirCert:
    def __init__(self, p):
        self.p = p
        self.pv = [int(v) for v in p]
        self.p2 = sum(v * v for v in self.pv)
        self.leaf = {}                    # (depth, lo tuple) -> ball
        self.by_ball = {}                 # ball -> set of leaf keys

    def propose(self, g, centres):
        bd = np.full((len(centres), K), np.inf)
        bi = np.full((len(centres), K), -1)
        for r, idx, t in g.trees:
            kk = min(K, len(idx))
            d, j = t.query(centres, k=kk)
            if kk == 1:
                d, j = d[:, None], j[:, None]
            img = idx[j]
            d = np.where(alive[g.owner[img]], d - r, np.inf)
            allD, allI = np.hstack([bd, d]), np.hstack([bi, img])
            o = np.argsort(allD, axis=1)[:, :K]
            bd, bi = np.take_along_axis(allD, o, 1), np.take_along_axis(allI, o, 1)
        return bd, bi

    def inside(self, g, lo, depth, img):
        i = int(g.owner[img])
        m = [int(v) for v in g.mlift[img]]
        Wl, pv, p2 = g.Wl, self.pv, self.p2
        Lsc = DEN << depth
        cen = [int(ci[i, r]) * (1 << depth) + Lsc * sum(Wl[r][c] * m[c] for c in range(3)) for r in range(4)]
        bound = p2 * int(mi[i]) ** 2 * Lsc * Lsc
        for dx in CHILD:
            s = [int(lo[c]) + dx[c] for c in range(3)]
            V = [DEN * sum(Wl[r][c] * s[c] for c in range(3)) - cen[r] for r in range(4)]
            vv = sum(v * v for v in V)
            vp = sum(V[r] * pv[r] for r in range(4))
            if RDEN * RDEN * (p2 * vv - vp * vp) >= bound:
                return False
        return True

    def cover(self, boxes):
        """boxes: list of (depth, lo tuple). Returns {key: ball} covering them, or None (budget/depth)."""
        stack = {}
        for d, lo in boxes:
            stack.setdefault(d, []).append(lo)
        stack = [(d, np.array(v, dtype=np.int64)) for d, v in sorted(stack.items(), reverse=True)]
        out, visited = {}, 0
        g = geo(self.p)
        while stack:
            depth, lo = stack.pop()
            if depth > MAXDEPTH:
                return None
            centres = (lo + 0.5) / (1 << depth) @ g.B.T
            bd, bi = self.propose(g, centres)
            split = np.zeros(len(lo), bool)
            for n in range(len(lo)):
                visited += 1
                for kk in range(K):
                    if bi[n, kk] >= 0 and np.isfinite(bd[n, kk]) and self.inside(g, lo[n], depth, bi[n, kk]):
                        out[(depth, tuple(int(v) for v in lo[n]))] = int(g.owner[bi[n, kk]])
                        break
                else:
                    if 0 < bd[n, 0] < np.inf:  # a box centre outside every live ball: this deletion opens a hole
                        return None
                    split[n] = True
            if split.any():
                stack.append((depth + 1, (2 * lo[split][:, None, :] + KIDS[None]).reshape(-1, 3)))
            if visited > BUDGET:
                return None
        return out

    def commit(self, new, removed_ball=None):
        if removed_ball is not None:
            for key in self.by_ball.pop(removed_ball, ()):
                del self.leaf[key]
        for key, b in new.items():
            self.leaf[key] = b
            self.by_ball.setdefault(b, set()).add(key)


t0 = time.time()
dirs = [DirCert(p) for p in all_dirs()]
for dc in dirs:
    new = dc.cover([(0, (0, 0, 0))])
    assert new is not None, f"start table not certified at {dc.p}"
    dc.commit(new)
nleaf = sum(len(dc.leaf) for dc in dirs)
print(f"# {src}: {len(C)} balls ({int((rad >= SKEL_R).sum())} skeleton); 72 directions certified, {nleaf} leaves, "
      f"k={K}, order={ORDER} [{time.time()-t0:.0f}s]", flush=True)

use = np.zeros(len(C))
for dc in dirs:
    for b, keys in dc.by_ball.items():
        use[b] += len(keys)
cand = [i for i in range(len(C)) if rad[i] < SKEL_R]
if ORDER == "use":
    cand.sort(key=lambda i: (use[i], rad[i]))
elif ORDER == "radius":
    cand.sort(key=lambda i: (rad[i], use[i]))
else:
    np.random.default_rng(int(ORDER)).shuffle(cand)
removed = 0
for n, b in enumerate(cand):
    alive[b] = False
    staged = []
    for dc in dirs:
        keys = list(dc.by_ball.get(b, ()))
        if not keys:
            continue
        new = dc.cover(keys)
        if new is None:
            break
        staged.append((dc, new))
    else:
        for dc, new in staged:
            dc.commit(new, removed_ball=b)
        removed += 1
        if removed % 100 == 0:
            np.savez(f"../results/d4-local-{tag}.npz", C=C[alive], rad=rad[alive])
    if any(b in dc.by_ball for dc in dirs):           # some direction could not be repaired: keep b
        alive[b] = True
    if n % 200 == 0:
        print(f"  tried {n + 1}/{len(cand)}: removed {removed}, alive {int(alive.sum())}, "
              f"leaves {sum(len(dc.leaf) for dc in dirs)} [{time.time()-t0:.0f}s]", flush=True)
np.savez(f"../results/d4-local-{tag}.npz", C=C[alive], rad=rad[alive])
print(f"\n== {len(C)} -> {int(alive.sum())} (removed {removed}); saved ../results/d4-local-{tag}.npz [{time.time()-t0:.0f}s]")
