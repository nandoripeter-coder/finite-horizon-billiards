"""(P3) The exact rational candidate, and its certificate.

The float candidate is FCC + octahedral + tetrahedral + a <111> orbit at t = 0.339429, radii
rho*s with rho = 1/(2 sqrt 2) -- every one of those numbers irrational.  `results/rationalise-t.out`
showed t = 1/3 costs almost nothing (RATIO' 0.966825 vs 0.966424: 1.2% OF the margin) while
dropping the centre denominator from 100 to 12, so the exact candidate is built at t = 1/3.

The radii are then chosen as rationals just below the tangency values, one binding pair each:

    r1 (FCC)   < 1/(2 sqrt 2)            = 0.35355339   [FCC-FCC, dmin = 1/sqrt2]
    r2 (oct)   < 1/2 - r1                             [FCC-oct,  dist = 1/2]
    r3 (tet)   < sqrt(3)/4 - r1                       [FCC-tet,  dist = sqrt3/4]
    r4 (<111>) < sqrt(1/6) - r1                       [FCC-orbit at (1/2,1/2,0), dist = 1/sqrt6]

Rounding DOWN makes disjointness strict for free and spends covering margin at delta/s_i; the
values below sit within 0.3% of tangency, so essentially the whole 3.3% margin survives.

Then: exact disjointness in Fractions, the float measurement for orientation, and the exact
box certificate for every direction of the A' set.

Run: python3 -u code/certify_candidate.py
"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))

import sys
from fractions import Fraction as F

import numpy as np

from certify import Plane, certify_direction, verify_records
from fastratio import DirectionSet
from wratio import check_set, rho_max, wratio

T = F(1, 3)
R_FCC = F(707, 2000)          # 0.35350    < 0.35355339
R_OCT = F(146, 1000)          # 0.146      < 0.1465
R_TET = F(159, 2000)          # 0.0795     < 0.07951270
R_111 = F(547, 10000)         # 0.0547     < 0.05474829


def exact_centres():
    """The 48 centres as exact rationals, with their radii.  Returns (C, R, species)."""
    C, R, sp = [], [], []
    fcc = [(F(0), F(0), F(0)), (F(1, 2), F(1, 2), F(0)),
           (F(1, 2), F(0), F(1, 2)), (F(0), F(1, 2), F(1, 2))]
    for c in fcc:
        C.append(c); R.append(R_FCC); sp.append("fcc")
    for c in [(F(1, 2), F(0), F(0)), (F(0), F(1, 2), F(0)),
              (F(0), F(0), F(1, 2)), (F(1, 2), F(1, 2), F(1, 2))]:
        C.append(c); R.append(R_OCT); sp.append("oct")
    for i in (F(1, 4), F(3, 4)):
        for j in (F(1, 4), F(3, 4)):
            for k in (F(1, 4), F(3, 4)):
                C.append((i, j, k)); R.append(R_TET); sp.append("tet")
    seen = []
    for sgn in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]:
        for shift in [(F(0), F(0), F(0)), (F(0), F(1, 2), F(1, 2)),
                      (F(1, 2), F(0), F(1, 2)), (F(1, 2), F(1, 2), F(0))]:
            for k in (1, -1):
                q = tuple((k * sgn[i] * T + shift[i]) % 1 for i in range(3))
                if q not in seen:
                    seen.append(q)
                    C.append(q); R.append(R_111); sp.append("111")
    return C, R, sp


def check_disjoint(C, R):
    """Exact: |c_i - c_j + n|^2 > (r_i + r_j)^2 for every distinct pair of BALLS, including
    each centre against its own translates.  Radii sum to < 0.71 < 1, so |n|_inf <= 1 suffices."""
    worst = None
    for i in range(len(C)):
        for j in range(i, len(C)):
            rr = (R[i] + R[j]) ** 2
            for na in (-1, 0, 1):
                for nb in (-1, 0, 1):
                    for nc in (-1, 0, 1):
                        if i == j and (na, nb, nc) == (0, 0, 0):
                            continue
                        d2 = ((C[i][0] - C[j][0] + na) ** 2 + (C[i][1] - C[j][1] + nb) ** 2
                              + (C[i][2] - C[j][2] + nc) ** 2)
                        if d2 <= rr:
                            return False, (i, j, (na, nb, nc), d2, rr)
                        slack = d2 - rr
                        if worst is None or slack < worst[0]:
                            worst = (slack, i, j, (na, nb, nc))
    return True, worst


if __name__ == "__main__":
    C, R, sp = exact_centres()
    print(f"exact candidate: {len(C)} balls, "
          f"{len(set(R))} radii, t = {T}, centre denominator "
          f"{np.lcm.reduce([x.denominator for c in C for x in c])}")
    for name, r in [("fcc", R_FCC), ("oct", R_OCT), ("tet", R_TET), ("<111>", R_111)]:
        n = sum(1 for x in sp if x == name.strip("<>")) or sum(1 for x in sp if x == "111")
        print(f"    {name:>6}  r = {str(r):>12} = {float(r):.6f}   x{n}")

    ok, info = check_disjoint(C, R)
    print(f"\n[1] EXACT disjointness (Fractions, no floats): {'PASS' if ok else 'FAIL'}")
    if ok:
        slack, i, j, n = info
        print(f"    tightest pair: balls {i} ({sp[i]}) and {j} ({sp[j]}) at n={n}, "
              f"|d|^2-(ri+rj)^2 = {slack} = {float(slack):.3e}")
    else:
        print(f"    violation: {info}")
        sys.exit(1)

    # ---- float orientation: how much covering margin does the rational snapping leave?
    Cf = np.array([[float(x) for x in c] for c in C])
    rho = float(R_FCC)
    sf = np.array([float(r / R_FCC) for r in R])
    rm = rho_max(Cf, sf)
    ds = DirectionSet(rho, C=Cf[:4], budget_mb=1400.0)
    check_set(ds, Cf, sf, rho)
    rt, bp, _ = wratio(Cf, sf, ds.dirs, tol=1e-9)
    print(f"\n[2] float orientation: rho = {rho:.6f}, rho_max = {rm:.9f}, "
          f"{len(ds)} directions")
    print(f"    max rho_p / rho = {rt * rm / rho:.6f} (worst {bp});  "
          f"covering margin = {1 - rt * rm / rho:.4%}")

    # ---- the exact direction set: no float may decide WHICH directions get tested
    from enumerate_exact import direction_set_exact
    C_big = [c for c, x in zip(C, sp) if x == "fcc"]
    print(f"\n[3] EXACT direction set (Corollary 4.3 in integer arithmetic):")
    P_exact, _rows, bad = direction_set_exact(C_big, R_FCC)
    assert not bad, f"k=2 hypothesis fails at {bad}"
    Pf = set()
    for d in ds.dirs:
        q = tuple(int(round(x)) for x in d.p)
        Pf.add(q if q[0] > 0 or (q[0] == 0 and (q[1] > 0 or (q[1] == 0 and q[2] > 0)))
               else tuple(-x for x in q))
    print(f"    exact vs float set: {len(P_exact)} vs {len(Pf)}, "
          f"missing from float = {len(P_exact - Pf)}, extra = {len(Pf - P_exact)}")

    # ---- the exact certificate
    print(f"\n[4] EXACT covering certificate, all {len(P_exact)} directions:")
    certificate = {"t": str(T), "radii": {k: str(v) for k, v in
                                          [("fcc", R_FCC), ("oct", R_OCT),
                                           ("tet", R_TET), ("111", R_111)]},
                   "centres": [[str(x) for x in c] for c in C],
                   "directions": {}}
    total, worst_boxes, failed = 0, (0, None), []
    for p in sorted(P_exact):
        pl = Plane(p)
        rec, fail = certify_direction(pl, C, R, max_depth=12, window=2)
        if fail:
            failed.append((p, len(fail)))
            print(f"    p={str(p):>14}  UNCERTIFIED: {len(fail)} boxes left", flush=True)
            continue
        good, msg = verify_records(pl, C, R, rec)
        if not good:
            failed.append((p, msg))
            print(f"    p={str(p):>14}  REPLAY FAILED: {msg}", flush=True)
            continue
        total += len(rec)
        if len(rec) > worst_boxes[0]:
            worst_boxes = (len(rec), p)
        certificate["directions"][str(p)] = [
            [str(a0), str(a1), str(b0), str(b1), i, j, k] for (a0, a1, b0, b1, i, j, k) in rec]
        print(f"    p={str(p):>14}  {len(rec):5d} boxes  (replayed OK)", flush=True)
    print(f"\n    total boxes = {total};  worst direction {worst_boxes[1]} "
          f"with {worst_boxes[0]}")
    print(f"    {'ALL DIRECTIONS CERTIFIED' if not failed else 'FAILURES: ' + str(failed)}")

    if not failed:
        import json
        path = ROOT + "/results/certificate-d3.json"
        with open(path, "w") as fh:
            json.dump(certificate, fh, indent=1)
        print(f"\n    certificate written to {path}  "
              f"({len(certificate['directions'])} directions, {total} boxes)")
        print("    Every entry is a pair of integers; checking it needs no floating point,")
        print("    no root, and no solver -- only rational arithmetic.")
