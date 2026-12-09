"""Deletion chain with repair for a closed D4 table (d = 4): remove a ball even if that opens a few directions,
polish against those directions (plus the near-critical ones), accept iff ALL directions |Bp|^2 <= R2 are closed
again.  Balls are tried smallest radius first; every acceptance is saved.

    TILE3=1 python3 -u code/d4_repair_delete.py <closed table.npz> <out.npz> [R2=18] [maxopen=8] [seed]
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fb_slp4 as F  # noqa: E402
import fb_slp4L as FL  # noqa: E402

src, out = sys.argv[1], sys.argv[2]
R2 = float(sys.argv[3]) if len(sys.argv) > 3 else 18
MAXOPEN = int(sys.argv[4]) if len(sys.argv) > 4 else 8
rng = np.random.default_rng(int(sys.argv[5]) if len(sys.argv) > 5 else 0)
z = np.load(src)
C, r, B = z["C"], z["rad"], z["B"]
FL.use(B)
subs = FL.line_subs_L(B, R2)


def worsts(C, r):
    out = []
    for S in subs:
        pi = S.vertices(C, r)[0]
        out.append(float(pi.max()) if len(pi) else -9.0)
    return np.array(out)


w_all = worsts(C, r)
print(f"start m={len(C)} worst {w_all.max():+.4e} ({len(subs)} dirs)", flush=True)
assert w_all.max() < 0, "start table is not closed"
tried = set()
order = list(np.argsort(r))
accepted = 0
while order:
    i = order.pop(0)
    key = tuple(np.round(C[i], 6))
    if key in tried:
        continue
    tried.add(key)
    ri = r[i]
    keep = np.ones(len(r), bool); keep[i] = False
    Ck, rk = C[keep], r[keep]
    wk = worsts(Ck, rk)
    opened = np.where(wk >= -1e-7)[0]
    if len(opened) > MAXOPEN:
        continue
    if len(opened):
        focus = sorted(set(opened) | set(np.argsort(-wk)[:3 * len(opened) + 6]))
        sub_f = [subs[k] for k in focus]
        Ck, rk, w, g = F.slp(Ck, rk, sub_f, np.zeros(len(Ck), bool), iters=25, tau=0.005, GAP=2e-5, window=0.01,
                             log=None, target=-2e-5, cap=30, weighted=False)
        wk = worsts(Ck, rk)
    if wk.max() < -1e-7:
        C, r = Ck, rk
        accepted += 1
        np.savez(out, C=C, rad=r, B=B, note=f"repair-delete m={len(C)} worst {wk.max():+.4e} (|Bp|^2<={R2})")
        print(f"  deleted ball r={ri:.4f} -> m={len(C)} worst {wk.max():+.4e}"
              f" (opened {len(opened)} dirs, repaired)", flush=True)
        order = [j if j < i else j - 1 for j in order]   # indices shift after deletion
    else:
        print(f"  ball {i}: opened {len(opened)}, repair failed (worst {wk.max():+.2e})", flush=True)
print(f"done: accepted {accepted}, m={len(C)}", flush=True)
