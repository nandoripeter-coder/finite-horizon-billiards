"""Certify (exact certify4d) every census direction of results/d4-lean-census.json on the 8-ball skeleton, and every
plane's p0 on the skeleton shrunk by that plane's delta.  Writes results/d4-lean-census-cert.json:
  dirs: {p: leaves or reason}, p0: {plane index: leaves or reason}.
usage: d4_lean_census_cert.py [shard k] [of m]"""
import json
import os
import sys
import numpy as np
os.environ.setdefault("BOXES", "2e6")
from certify4d import certify  # noqa: E402

k = int(sys.argv[1]) if len(sys.argv) > 1 else 0
m = int(sys.argv[2]) if len(sys.argv) > 2 else 1
skel = "../results/d4-skel-D4star6.npz"
z = np.load(skel)
d = json.load(open("../results/d4-lean-census.json"))
OPEN = {(0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 3)}
out = {"dirs": {}, "p0": {}}
jobs = [("d", tuple(p)) for p in d["census"]] + [("p", i) for i in range(len(d["planes"]))]
jobs = [j for i, j in enumerate(jobs) if i % m == k]
for kind, x in jobs:
    if kind == "d":
        if tuple(sorted(abs(v) for v in x)) in OPEN:
            continue
        r = certify(skel, x, 24)
        out["dirs"][str(x)] = r["leaves"] if r["ok"] else r["reason"]
        if not r["ok"]:
            print("FAIL", x, r["reason"], flush=True)
    else:
        P = d["planes"][x]
        sh = f"/tmp/skel-sh{P['delta']}.npz"
        if not os.path.exists(sh):
            np.savez(sh, C=z["C"], rad=np.round(z["rad"] - P["delta"], 4))
        r = certify(sh, tuple(P["p0"]), 24)
        out["p0"][str(x)] = r["leaves"] if r["ok"] else r["reason"]
        if not r["ok"]:
            print("FAIL p0", x, P["p0"], r["reason"], flush=True)
print(f"shard {k}/{m}: {len(out['dirs'])} dirs, {len(out['p0'])} p0; leaves "
      f"{sum(v for v in list(out['dirs'].values()) + list(out['p0'].values()) if isinstance(v, int))}", flush=True)
json.dump(out, open(f"../results/d4-lean-census-cert-{k}of{m}.json", "w"))
