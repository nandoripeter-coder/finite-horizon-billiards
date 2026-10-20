"""Few-balls programme: the exact end-to-end verifier for an arbitrary unequal-radius table on T^3.

A configuration is a JSON file
    {"name": ..., "torus": "Z3" | "FCC" | ..., "count_on_torus": m,
     "balls": [[x, y, z, r], ...]}           # each entry a string fraction, e.g. "1/4"
listing the balls of ONE period of Z^3 (a table on R^3/Lambda with Lambda > Z^3 is listed by its
Z^3 lift; "count_on_torus" is then the count per fundamental domain of Lambda).

Pipeline (all exact, Fractions):
  1. disjointness of every pair of balls and translates (radii <= 1/2 so |n|_inf <= 1 suffices);
  2. choose the "big" subfamily S = balls of radius >= rho (tried for each distinct radius rho,
     largest first) and compute the index set P(rho) (the set 𝒫 of Section 4.5 of the paper): outside
     P, the equal balls of radius rho about S already block every line.  The k = 2 hypothesis
     (no free slab) must hold for S, else the next rho is tried;
  3. certify every p in P by an exact quadtree covering certificate with ALL balls.

PASS means: disjoint, and no free line (modulo the correctness of the reduction to 𝒫, which
the Lean proofs establish independently).  On failure the first failing
direction and an uncovered box are reported, which is what the searches feed back on.

    python3 -u code/fb_verify.py config.json [--depth 16]
"""

import json
import sys
import time
from fractions import Fraction as F

from certify import Plane, certify_tree, certify_direction  # noqa: E402
from enumerate_exact import direction_set_exact  # noqa: E402


def load(path):
    with open(path) as f:
        cfg = json.load(f)
    C = [tuple(F(x) % 1 for x in b[:3]) for b in cfg["balls"]]
    R = [F(b[3]) for b in cfg["balls"]]
    return cfg, C, R


def save(path, C, R, name="", torus="Z3", count=None, extra=None):
    cfg = {"name": name, "torus": torus, "count_on_torus": count if count else len(C),
           "balls": [[str(c[0]), str(c[1]), str(c[2]), str(r)] for c, r in zip(C, R)]}
    if extra:
        cfg.update(extra)
    with open(path, "w") as f:
        json.dump(cfg, f, indent=1)


def check_disjoint(C, R):
    """Exact.  Returns (ok, (slack, i, j, n)) with the tightest pair, or (False, violation)."""
    assert all(0 < r <= F(1, 2) for r in R), "radii must lie in (0, 1/2]"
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
                        if worst is None or d2 - rr < worst[0]:
                            worst = (d2 - rr, i, j, (na, nb, nc))
    return True, worst


def index_set(C, R, verbose=False):
    """(rho, P) for the largest rho whose subfamily satisfies the k=2 hypothesis, else None."""
    for rho in sorted(set(R), reverse=True):
        S = [c for c, r in zip(C, R) if r >= rho]
        P, rows, bad = direction_set_exact(S, rho, verbose=False)
        if verbose:
            print(f"    rho={rho} ({float(rho):.5f}) |S|={len(S)}: "
                  + (f"|P|={len(P)}" if not bad else f"k=2 fails at {len(bad)} normals, e.g. {bad[0][0]}"))
        if not bad:
            return rho, S, P
    return None


def verify(C, R, depth=16, verbose=True, stop_at_first=True):
    t0 = time.time()
    ok, info = check_disjoint(C, R)
    if not ok:
        if verbose:
            print(f"DISJOINTNESS FAIL: {info}")
        return {"pass": False, "reason": "overlap", "info": str(info)}
    if verbose:
        print(f"[1] disjoint; tightest slack {float(info[0]):.3e}")
    ix = index_set(C, R, verbose=verbose)
    if ix is None:
        if verbose:
            print("[2] no subfamily satisfies the k=2 hypothesis -- verifier does not apply")
        return {"pass": False, "reason": "k2"}
    rho, S, P = ix
    dirs = sorted(P, key=lambda p: sum(x * x for x in p))
    if verbose:
        print(f"[2] rho={rho}, |S|={len(S)}, {len(dirs)} directions to certify")
    total, fails = 0, []
    for p in dirs:
        pl = Plane(p)
        tree, n = certify_tree(pl, C, R, max_depth=depth, window=2)
        if tree is None:
            fails.append(p)
            if verbose:
                print(f"    FAIL p={p}")
            if stop_at_first:
                break
        else:
            total += n
    res = {"pass": not fails, "n_dirs": len(dirs), "leaves": total, "rho": str(rho),
           "fails": [list(p) for p in fails], "secs": round(time.time() - t0, 1)}
    if verbose:
        print(f"[3] {'PASS' if not fails else 'FAIL'}: {res}")
    return res


def uncovered_points(p, C, R, depth=12, limit=200):
    """Centres (as 3-vectors in R^3, lying in p^perp coordinates' preimage) of boxes the
    certificate could not cover at `depth` -- witnesses of (near-)free lines of direction p.
    Returned as plane coordinates (a, b) in the basis pi_p(u), pi_p(v), floats."""
    pl = Plane(p)
    _, failures = certify_direction(pl, C, R, max_depth=depth, window=2)
    pts = [(float(a0 + a1) / 2, float(b0 + b1) / 2) for a0, a1, b0, b1 in failures]
    return pts[:limit] if limit else pts


if __name__ == "__main__":
    path = sys.argv[1]
    depth = int(sys.argv[sys.argv.index("--depth") + 1]) if "--depth" in sys.argv else 16
    cfg, C, R = load(path)
    print(f"{cfg.get('name', path)}: {len(C)} balls on Z3 lift, "
          f"{cfg.get('count_on_torus')} on torus {cfg.get('torus')}")
    res = verify(C, R, depth=depth, stop_at_first="--all" not in sys.argv)
    sys.exit(0 if res["pass"] else 1)
