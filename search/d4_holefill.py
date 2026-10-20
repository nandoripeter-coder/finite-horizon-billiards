"""d=4 hole fill: certify each direction of REPS with OPEN_COLLECT=1 (certify4d.py), which lists EVERY float-open box
instead of stopping at the first; for each open box take the line through its centre and insert the largest ball on
the 1/96 grid (radius k/10000 <= RCAP) that reaches it, skipping holes already closed by a ball inserted in this
run. For the D4*+6 axis slivers (gaps ~1e-4, area ~1e-8: invisible to random sampling, one at a time for
d4_target.py). Exact disjointness is re-checked by d4_grow.py afterwards.

usage: REPS=... RCAP=0.0999 d4_holefill.py <in.npz> <out.npz>
"""
import itertools
import os
import sys
import numpy as np
from scipy.spatial import cKDTree

os.environ["OPEN_COLLECT"] = "1"
os.environ.setdefault("BOXES", "4e6")
os.environ.setdefault("OPEN_MAX", "3e5")      # 2e4 was exhausted inside ONE long sliver (1 ball per direction)
from certify4d import certify, reduced_basis  # noqa: E402

src, out = sys.argv[1], sys.argv[2]
RCAP = float(os.environ.get("RCAP", "0.0999"))
GAP = 2e-4
REPS = [tuple(int(x) for x in s.split(",")) for s in os.environ["REPS"].split(";")]
z = np.load(src)
C, R = list(z["C"] % 1), list(z["rad"])


def all_dirs():
    out_ = set()
    for rep in REPS:
        for perm in itertools.permutations(rep):
            for sg in itertools.product((1, -1), repeat=4):
                v = tuple(a * b for a, b in zip(perm, sg))
                first = next(x for x in v if x)
                out_.add(v if first > 0 else tuple(-x for x in v))
    return sorted(out_)


def free_radius(P, Ca, Ra):
    tree = cKDTree(Ca, boxsize=1.0)
    d, j = tree.query(P, k=min(32, len(Ca)))
    f = (d - Ra[j]).min(1)
    rmax = Ra.max()
    for i in np.nonzero(d[:, -1] < f + rmax)[0]:
        idx = tree.query_ball_point(P[i], f[i] + rmax)
        if idx:
            dd = np.linalg.norm(((Ca[idx] - P[i] + .5) % 1) - .5, axis=1)
            f[i] = min(f[i], (dd - Ra[idx]).min())
    return f - GAP


def line_dist(c, x0, pv):
    w = ((c - x0 + .5) % 1) - .5
    return np.linalg.norm(w - (w @ pv) / (pv @ pv) * pv)


def blocked_by(cs, rs, x0, pv):
    """does one of the balls (cs, rs) meet the line x0 + t pv (mod Z^4)? (pv integer: t in [0,1) covers it)"""
    if not cs:
        return False
    cs, rs = np.array(cs), np.array(rs)
    ts = np.linspace(0, 1, 64 * int(np.abs(pv).max()), endpoint=False)
    D = ((cs[:, None, :] - x0[None, None, :] - ts[None, :, None] * pv[None, None, :] + .5) % 1) - .5
    return bool((np.linalg.norm(D, axis=2) < rs[:, None]).any())


added, newC, newR = 0, [], []
SEED = os.environ.get("SEED")                  # set: random order of directions and of the open boxes (other basins)
rng = np.random.default_rng(int(SEED)) if SEED else None
DIRS = all_dirs()
if rng is not None:
    DIRS = [DIRS[i] for i in rng.permutation(len(DIRS))]
for p in DIRS:
    res = certify((np.array(C), np.array(R)), p, maxdepth=22)
    if res["ok"]:
        continue
    W, Q, B = reduced_basis(p)
    pv = np.array(p, float)
    ops = res.get("opens", [])
    if not ops and res.get("worst_gap") and res["worst_gap"][1] is not None:
        # no float-open box but not certified (depth exceeded at a near-tangency of two projected balls):
        # treat the tightest box as a hole -- a ball through it gives the certifier a comfortable cover there
        ops = [res["worst_gap"][1]]
    nadd = 0
    if rng is not None:
        ops = [ops[i] for i in rng.permutation(len(ops))]
    for depth, lo in ops:
        x0 = (W.astype(float) @ ((np.array(lo) + 0.5) / (1 << depth))) % 1
        if blocked_by(newC, newR, x0, pv):
            continue
        Ca, Ra = np.array(C), np.array(R)
        line = (x0[None, :] + np.linspace(0, 1, 400, endpoint=False)[:, None] * pv[None, :]) % 1
        f = free_radius(line, Ca, Ra)
        best = None
        for i in np.argsort(-f)[:40]:
            g = np.rint(line[i] * 96) / 96 % 1
            cands = [(g + np.array(o) / 96) % 1 for o in itertools.product((-1, 0, 1), repeat=4)]
            fc = free_radius(np.array(cands), Ca, Ra)
            for c, fr in zip(cands, fc):
                r = min(np.floor(fr * 10000) / 10000, RCAP)
                dl = line_dist(c, x0, pv)
                if r > 0.005 and dl < r and (best is None or r - dl > best[2]):
                    best = (c, r, r - dl)
            if best:
                break
        if best:
            C.append(best[0]); R.append(best[1]); newC.append(best[0]); newR.append(best[1]); nadd += 1
    added += nadd
    print(f"  {p}: {res['reason']}, {len(ops)} open boxes -> {nadd} balls", flush=True)
np.savez(out, C=np.array(C), rad=np.array(R))
print(f"# {src}: {len(z['C'])} balls; hole fill added {added} -> {len(C)}; saved {out}", flush=True)
