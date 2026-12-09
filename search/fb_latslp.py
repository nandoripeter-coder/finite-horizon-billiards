"""Few-balls LATTICE TRACK, joint SLP: balls AND lattice shape move in the same LP step.

fb_lat.py optimises the lattice basis B by a blind (1+1)-ES around a full inner SLP.  Here the shape is
an LP variable.  Deform physical space by x -> (I + M) x, M symmetric traceless (5 parameters: rotations
and volume are gauge), centres fixed in LATTICE coordinates (they ride along with the lattice).  For a
hole vertex v of direction p, determined by projected sites q_t (t = 1..3) with implicit-function
weights w_t (fb_slp.Dir.grad: sum w_t = 1, sum w_t u_t = 0):

    dv = - sum_t w_t  u_t^T  (E M E^T)  q_t                      (q_t, u_t in plane coordinates)

(E = orthonormal plane frame; q_t = projection of the lattice translate that carries the site; the origin
cancels because sum w_t u_t = 0).  Pair gaps |B z| - r_i - r_j:  dgap = zhat^T M zhat |B z|.

The working set of directions is a fixed set of PHYSICAL directions (integer vectors in the current
lattice coordinates, mapped through every LLL relabelling), so a step can never "improve" by a bad
direction leaving the set.  Between rounds it is topped up with every primitive lattice direction of
physical length^2 <= R2 (superlattice blind spot: enumerate by lattice length, not integer norm).

    python3 -u code/fb_latslp.py polish --start results/fewballs/lat-m5-best-p104.json
    python3 -u code/fb_latslp.py random --equal --m 7 --starts 40
    python3 -u code/fb_latslp.py fdcheck --start results/fewballs/lat-m5-best-p104.json
"""
import argparse
import itertools
import json
import math
import sys
import time

import numpy as np
from scipy.optimize import linprog

import fb_slp  # noqa: E402
import fb_lat  # noqa: E402
from certify import Plane as _Plane  # noqa: E402

_PC = {}
# pairs given to the LP: one joint step (centres + shape) can move a pair by ~0.1, so the 0.02 window of
# fb_slp let far pairs collide unseen (2026-10-22: equal-radius runs ended with overlap -0.069).
PAIRWIN = 0.25


def _cached_plane(p):
    p = tuple(int(x) for x in p)
    if p not in _PC:
        _PC[p] = _Plane(p)
    return _PC[p]


fb_slp.Plane = _cached_plane            # Plane(p) is basis-independent; Dirs are rebuilt every step

_s2, _s6 = 1 / math.sqrt(2), 1 / math.sqrt(6)
SK = [np.diag([_s2, -_s2, 0]), np.diag([_s6, _s6, -2 * _s6])]
for a, b in [(0, 1), (0, 2), (1, 2)]:
    S = np.zeros((3, 3)); S[a, b] = S[b, a] = _s2; SK.append(S)
NS = len(SK)


def canon(p):
    p = [int(round(x)) for x in p]
    for x in p:
        if x:
            return tuple(p) if x > 0 else tuple(-y for y in p)
    raise ValueError("zero direction")


def dirs_by_length(B, R2):
    """canonical primitive integer p with |B p|^2 <= R2"""
    R = math.sqrt(R2)
    lim = [int(math.ceil(R * np.linalg.norm(row))) for row in np.linalg.inv(B)]
    out = set()
    for p in itertools.product(*[range(-L, L + 1) for L in lim]):
        if not any(p) or math.gcd(math.gcd(abs(p[0]), abs(p[1])), abs(p[2])) != 1:
            continue
        v = B @ np.array(p, float)
        if v @ v <= R2:
            out.add(canon(p))
    return out


def build(B, P):
    fb_slp.BASIS = B
    Binv = np.linalg.inv(B)
    dirs = []
    for p in sorted(P):
        d = fb_slp.Dir(p)
        Eph = d.E @ Binv                                  # (2,3) orthonormal plane frame, physical
        d.G = [Eph @ S @ Eph.T for S in SK]
        dirs.append(d)
    return dirs


def pair_full(C, r, B, window=fb_slp.WINDOW):
    """fb_slp.pair_gaps plus the physical pair vector dd"""
    out = []
    m = len(r)
    for i in range(m):
        for j in range(i, m):
            d = C[i] - C[j]
            d = d - np.round(d)
            for o in fb_slp.OFF3:
                if i == j and not o.any():
                    continue
                dd = B @ (d + o)
                L = np.linalg.norm(dd)
                gap = L - r[i] - r[j]
                if gap < window:
                    out.append((gap, i, j, B.T @ (dd / L), dd))
    return out


def evaluate(B, C, r, P):
    dirs = build(B, P)
    worst, _mg, allv, _pg = fb_slp.merit(dirs, C, r)
    pg = pair_full(C, r, B, window=PAIRWIN)
    mingap = min([g for g, *_ in pg], default=1.0)
    return dirs, worst, mingap, allv, pg


def shape_grad(d, x, trip):
    """d v / d mu (length NS) for a vertex of Dir d"""
    diff = np.array([x - s for _, s in trip])
    n = np.linalg.norm(diff, axis=1)
    u = diff / n[:, None]
    if len(trip) == 3:
        J = np.concatenate([u, -np.ones((3, 1))], 1)
        if abs(np.linalg.det(J)) < 1e-9:
            trip, u = trip[:1], u[:1]
            w = np.ones(1)
        else:
            w = -np.linalg.solve(J.T, np.array([0, 0, 1.0]))
    else:
        w = np.ones(1)
    q = np.array([s for _, s in trip])
    return np.array([-sum(w[t] * (u[t] @ G @ q[t]) for t in range(len(w))) for G in d.G])


def deform(B, mu):
    M = sum(mk * S for mk, S in zip(mu, SK))
    B2 = (np.eye(3) + M) @ B
    return B2 / abs(np.linalg.det(B2)) ** (1 / 3)


def relabel(B, C, P):
    """LLL-reduce; same physical configuration in the new lattice coordinates"""
    B2, U = fb_lat.lll(B)
    if np.array_equal(U, np.eye(3)):
        return B, C, P
    Ui = np.round(np.linalg.inv(U))
    return B2, (C @ Ui.T) % 1, {canon(Ui @ np.array(p, float)) for p in P}


def slp(B, C, r, P, iters=200, tau=0.01, tauB=None, GAP=2e-5, target=3e-4, RMIN=0.004, equal=False,
        log=None, inv=None, fixed=None):
    """inv: pairs (i, j) with c_j = -c_i, r_j = r_i (inversion y -> -y, a symmetry of every lattice);
    fixed: balls at half-lattice points (fixed by the inversion; centre does not move)."""
    C, r = C.copy() % 1, r.copy()
    m = len(r)
    nvar = 4 * m + NS + 1
    tauB = tau if tauB is None else tauB
    dirs, worst, mingap, allv, pg = evaluate(B, C, r, P)
    score = max(worst, GAP - mingap)
    for it in range(iters):
        if worst < -target and mingap > GAP / 2:
            return B, C, r, P, worst, True
        A, b = [], []
        for d in dirs:
            for v, x, trip in allv[d.p]:
                A.append(np.concatenate([d.grad(x, v, trip, r, m), shape_grad(d, x, trip), [1.0]]))
                b.append(-v)
        for gap, i, j, u, dd in pg:
            row = np.zeros(nvar)
            if i != j:
                row[3 * i:3 * i + 3] -= u
                row[3 * j:3 * j + 3] += u
            row[3 * m + i] += 1
            row[3 * m + j] += 1
            L = np.linalg.norm(dd)
            row[4 * m:4 * m + NS] = [-(dd @ S @ dd) / L for S in SK]
            A.append(row)
            b.append(gap - GAP)
        if not A:
            return B, C, r, P, worst, True
        cost = np.zeros(nvar); cost[-1] = -1.0
        tb = 0.0 if FIXLAT else tauB                  # --fixlattice: Q1/Q2 on the given torus (e.g. Z^3)
        bnds = ([(-tau, tau)] * (3 * m) + [(max(-tau, RMIN - rk), min(tau, 0.75 - rk)) for rk in r]
                + [(-tb, tb)] * NS + [(None, None)])
        Aeq = []
        if equal:
            for k in range(1, m):
                row = np.zeros(nvar); row[3 * m] = 1; row[3 * m + k] = -1; Aeq.append(row)
        for i, j in inv or []:
            for t in range(3):
                row = np.zeros(nvar); row[3 * i + t] = 1; row[3 * j + t] = 1; Aeq.append(row)
            row = np.zeros(nvar); row[3 * m + i] = 1; row[3 * m + j] = -1; Aeq.append(row)
        for k in fixed or []:
            for t in range(3):
                bnds[3 * k + t] = (0, 0)
        Aeq = np.array(Aeq) if Aeq else None
        res = linprog(cost, A_ub=np.array(A), b_ub=np.array(b), bounds=bnds, method="highs",
                      A_eq=Aeq, b_eq=None if Aeq is None else np.zeros(len(Aeq)))
        if res.status != 0:
            tau /= 2; tauB /= 2
            if tau < 1e-7:
                break
            continue
        D = res.x
        C2 = (C + D[:3 * m].reshape(m, 3)) % 1
        r2 = r + D[3 * m:4 * m]
        if equal:
            r2[:] = r2[0]
        for i, j in inv or []:                       # exact symmetry (LP equalities hold to ~1e-12)
            C2[j] = (-C2[i]) % 1; r2[j] = r2[i]
        B2 = deform(B, D[4 * m:4 * m + NS])
        B2, C2, P2 = relabel(B2, C2, P)
        dirs2, w2, g2, allv2, pg2 = evaluate(B2, C2, r2, P2)
        s2 = max(w2, GAP - g2)
        if s2 < score and g2 > 0:          # never accept overlap, even while the worst hole dominates the score
            B, C, r, P, dirs, worst, mingap, allv, pg, score = B2, C2, r2, P2, dirs2, w2, g2, allv2, pg2, s2
            tau = min(tau * 1.5, 0.05); tauB = min(tauB * 1.5, 0.05)
        else:
            tau /= 2; tauB /= 2
            if tau < 1e-7:
                break
        if log and it % 10 == 0:
            log(f"      it {it}: worst {worst:+.4e} mingap {mingap:+.2e} tau {tau:.1e} dirs {len(P)}")
    return B, C, r, P, worst, worst < 0 and mingap > 0


def run(B, C, r, args, log=print, rng=None):
    """run_once, then basin hopping: while the result is not feasible and kicks remain, perturb the lattice shape
    (x -> (I + M) x, |M| ~ kick_b) and the centres (~ kick_c in lattice coords), re-run, keep the best."""
    best = run_once(B, C, r, args, log)
    kicks = getattr(args, "kicks", 0)
    rng = rng if rng is not None else np.random.default_rng(getattr(args, "seed", 0) + 99)
    for k in range(kicks):
        if best[3] < 0:
            break
        Bb, Cb, rb, _ = best
        mu = (0.0 if FIXLAT else getattr(args, "kick_b", 0.03)) * rng.normal(size=NS)
        Ck = (Cb + getattr(args, "kick_c", 0.03) * rng.normal(size=Cb.shape)) % 1
        log(f"    kick {k + 1}/{kicks} from {best[3]:+.4e}", flush=True)
        res = run_once(deform(Bb, mu), Ck, rb * 0.97, args, log)
        if res[3] < best[3]:
            best = res
    return best


def run_once(B, C, r, args, log=print):
    """rounds of joint SLP, topping up the physical direction set between rounds"""
    B = fb_lat.normalise(B)
    B, C, P = relabel(B, C % 1, set())
    P = dirs_by_length(B, args.r2)
    if args.equal:
        r = np.full(len(r), r.min())
    r = fb_lat_make_disjoint(B, C, r, args.equal)
    t0 = time.time()
    prev = math.inf
    for rnd in range(args.rounds):
        B, C, r, P, worst, ok = slp(B, C, r, P, iters=args.iters, equal=args.equal,
                                     log=log if args.verbose else None, inv=INV, fixed=FIXED, GAP=args.gap)
        new = dirs_by_length(B, args.r2) - P
        log(f"    [{time.time()-t0:.0f}s] round {rnd}: worst {worst:+.4e} over {len(P)} dirs; "
            f"{len(new)} new by length", flush=True)
        if not new and (ok or worst > prev - 1e-6):        # same set and no progress: done
            break
        prev = worst if not new else math.inf
        P |= new
    mg = min([g for g, *_ in pair_full(C, r, B, window=10.0)])
    log(f"    final min pair gap {mg:+.3e}" + ("  OVERLAP" if mg <= 0 else ""), flush=True)
    return B, C, r, worst


INV, FIXED = None, None
FIXLAT = False


def load_any(path):
    """(B, C lattice coords, r, name) from an fb_lat/fb_latslp json, an fb_verify_lat json (rational Gram) or an
    fb_verify Z^3 json ("balls" = [x, y, z, r] on R^3/Z^3)."""
    from fractions import Fraction as Fr
    cfg = json.load(open(path))
    if "basis_columns" in cfg:
        return (np.array(cfg["basis_columns"]).T, np.array(cfg["centres_lattice"]) % 1, np.array(cfg["radii"]),
                cfg.get("name", path))
    balls = np.array([[float(Fr(x)) for x in b] for b in cfg["balls"]])
    if "gram" in cfg:
        Gm = np.array([[float(Fr(x)) for x in row] for row in cfg["gram"]])
        B = np.linalg.cholesky(Gm).T
    else:
        assert cfg.get("torus", "Z3") == "Z3", "only Z^3 fb_verify tables"
        B = np.eye(3)
    return B, balls[:, :3] % 1, balls[:, 3], cfg.get("name", path)


def symmetrise(B, C, r, inv, fixed):
    """move fixed[0] to the nearest half-lattice point, then make the configuration exactly inversion-symmetric:
    for (i, j): c_i <- (c_i - c_j*)/2 with c_j* the image of c_j nearest -c_i, c_j = -c_i, r_i = r_j = mean"""
    C = C.copy() % 1; r = r.copy()
    if fixed:
        k = fixed[0]
        h = np.round(C[k] * 2) / 2
        C = (C + (h - C[k])) % 1
        for k in fixed:
            C[k] = np.round(C[k] * 2) / 2 % 1
    for i, j in inv:
        d = (-C[j]) - C[i]
        d -= np.round(d)
        C[i] = (C[i] + d / 2) % 1
        C[j] = (-C[i]) % 1
        r[i] = r[j] = (r[i] + r[j]) / 2
    return C, r


def fb_lat_make_disjoint(B, C, r, equal):
    fb_slp.BASIS = B
    fb_slp.RTIE = equal
    out = fb_lat.make_disjoint(C, r.copy())
    fb_slp.RTIE = False
    return out


def save(path, B, C, r, note):
    fb_lat.save(path, B, C, r, note)


def fdcheck(args):
    """finite-difference check of shape_grad (vertex values) and the pair-gap shape row"""
    cfg = json.load(open(args.start))
    B = np.array(cfg["basis_columns"]).T; C = np.array(cfg["centres_lattice"]) % 1; r = np.array(cfg["radii"])
    rng = np.random.default_rng(args.seed)
    if args.perturb:
        C = (C + args.perturb * rng.normal(size=C.shape)) % 1
        B = fb_lat.normalise(B @ (np.eye(3) + args.perturb * rng.normal(size=(3, 3))))
    B, C, P = relabel(B, C, set())
    P = sorted(dirs_by_length(B, args.r2))[:args.ndirs]
    dirs = build(B, P)
    eps = 1e-6
    worst_rel = 0.0
    nchk = 0
    for d in dirs:
        vs = d.vertices(C, r)
        if not vs:
            continue
        v, x, trip = max(vs, key=lambda t: t[0])
        if len(trip) != 3:
            continue
        g = shape_grad(d, x, trip)
        fd = []
        for k in range(NS):
            vals = []
            for sgn in (1, -1):
                mu = np.zeros(NS); mu[k] = sgn * eps
                B2 = deform(B, mu)
                fb_slp.BASIS = B2
                vals.append(max(t[0] for t in fb_slp.Dir(d.p).vertices(C, r)))
            fd.append((vals[0] - vals[1]) / (2 * eps))
        fd = np.array(fd)
        err = np.abs(fd - g).max() / max(np.abs(fd).max(), 1e-3)
        worst_rel = max(worst_rel, err)
        nchk += 1
        if err > 1e-3:
            print(f"  p={d.p} v={v:+.4e} analytic {np.round(g, 5)} fd {np.round(fd, 5)} rel {err:.1e}")
    # pair gaps
    pg = pair_full(C, r, B, window=10)
    perr = 0.0
    for gap, i, j, u, dd in pg[:40]:
        L = np.linalg.norm(dd)
        for k in range(NS):
            an = (dd @ SK[k] @ dd) / L
            mu = np.zeros(NS); mu[k] = eps
            Bp = deform(B, mu); mu[k] = -eps; Bm = deform(B, mu)
            z = np.linalg.solve(B, dd)
            fd = (np.linalg.norm(Bp @ z) - np.linalg.norm(Bm @ z)) / (2 * eps)
            perr = max(perr, abs(fd - an))
    print(f"fdcheck: {nchk} top vertices, max relative error {worst_rel:.2e}; pair rows max abs error {perr:.2e}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["random", "polish", "fdcheck", "delete", "insert"])
    ap.add_argument("--start", default=None)
    ap.add_argument("--m", type=int, default=5)
    ap.add_argument("--equal", action="store_true")
    ap.add_argument("--family", default="any")
    ap.add_argument("--starts", type=int, default=20)
    ap.add_argument("--r2", type=float, default=50.0, help="physical length^2 of the direction set (det B = 1)")
    ap.add_argument("--iters", type=int, default=200)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--tag", default="jl")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--ndirs", type=int, default=60)
    ap.add_argument("--perturb", type=float, default=0.0)
    ap.add_argument("--gap", type=float, default=2e-5, help="pair-gap floor kept by the LP")
    ap.add_argument("--kicks", type=int, default=0, help="basin-hopping kicks per start when not yet feasible")
    ap.add_argument("--kick_b", type=float, default=0.03)
    ap.add_argument("--kick_c", type=float, default=0.03)
    ap.add_argument("--fixlattice", action="store_true", help="freeze the lattice shape (Q1/Q2 on the start's torus)")
    ap.add_argument("--which", default="", help="delete mode: comma-separated ball indices to try")
    ap.add_argument("--inv", default="", help="inversion pairs, e.g. 0-1,2-4")
    ap.add_argument("--fix", default="", help="balls at half-lattice points, e.g. 3")
    args = ap.parse_args()
    FIXLAT = args.fixlattice
    if args.inv or args.fix:
        INV = [tuple(int(x) for x in q.split("-")) for q in args.inv.split(",") if q]
        FIXED = [int(x) for x in args.fix.split(",") if x]
    rng = np.random.default_rng(args.seed)
    kind = "eq" if args.equal else "any"
    if args.mode == "fdcheck":
        fdcheck(args)
    elif args.mode == "insert":
        # inverse of a deletion chain: add one ball at a deep hole (lifted to a random point of its line), polish
        B0, C0, r0, nm = load_any(args.start)
        m0 = len(r0)
        B0, C0, _ = relabel(fb_lat.normalise(B0), C0 % 1, set())
        dirs, worst, _, allv, _ = evaluate(B0, C0, r0, dirs_by_length(B0, args.r2))
        holes = sorted(((v, d, x) for d in dirs for v, x, _ in allv[d.p]), key=lambda t: -t[0])
        print(f"[insert] {args.start}: {nm} ({m0} balls), worst {worst:+.4e}; {len(holes)} hole vertices", flush=True)
        Binv = np.linalg.inv(B0)
        for k in range(args.starts):
            v, d, x = holes[k % min(len(holes), 12)]
            w = B0 @ np.array(d.p, float)
            Eph = d.E @ Binv
            X = Eph.T @ x + rng.random() * w                     # a point on the hole's line
            c_new = (Binv @ X) % 1
            C = np.vstack([C0, c_new]); r = np.append(r0, r0.min() if args.equal else max(v + 0.05, 0.05))
            print(f"[insert {k}] at hole {v:+.4e} of p={d.p}; m={m0 + 1} {kind}", flush=True)
            B, C2, r2, w2 = run(B0.copy(), C, r, args, rng=rng)
            out = f"results/fewballs/jl-{args.tag}-{kind}-m{m0 + 1}-i{k}.json"
            save(out, B, C2, r2, f"fb_latslp insert {k} into {args.start}: {kind} m={m0 + 1} float worst {w2:.3e}")
            print(f"  -> worst {w2:+.4e}  saved {out}" + ("  CANDIDATE (float)" if w2 < 0 else ""), flush=True)
    elif args.mode == "delete":
        # deletion chain step: remove each ball in turn from a known table, free the lattice, joint polish (+ kicks)
        B0, C0, r0, nm = load_any(args.start)
        m0 = len(r0)
        order = [int(x) for x in args.which.split(",")] if args.which else list(range(m0))
        print(f"[delete] {args.start}: {nm} ({m0} balls); trying {order}", flush=True)
        for k in order:
            keep = [i for i in range(m0) if i != k]
            print(f"[delete {k}] m={m0 - 1} {kind}", flush=True)
            B, C, r, worst = run(B0.copy(), C0[keep].copy(), r0[keep].copy(), args, rng=rng)
            out = f"results/fewballs/jl-{args.tag}-{kind}-m{m0 - 1}-d{k}.json"
            save(out, B, C, r, f"fb_latslp delete {k} from {args.start}: {kind} m={m0 - 1} float worst {worst:.3e}")
            print(f"  -> worst {worst:+.4e}  saved {out}" + ("  CANDIDATE (float)" if worst < 0 else ""), flush=True)
    elif args.mode == "polish":
        B0, C0, r0, nm = load_any(args.start)
        print(f"[polish] {args.start}: {nm}", flush=True)
        if INV or FIXED:
            C0, r0 = symmetrise(B0, C0, r0, INV or [], FIXED or [])
            print(f"  symmetrised: inversion pairs {INV}, fixed {FIXED}", flush=True)
        B, C, r, worst = run(B0, C0, r0, args)
        out = f"results/fewballs/jl-{args.tag}-polish-m{len(r0)}.json"
        save(out, B, C, r, f"fb_latslp polish {args.tag} float worst {worst:.3e} (|Bp|^2 <= {args.r2})")
        print(f"  -> worst {worst:+.4e}  saved {out}" + ("  CANDIDATE (float)" if worst < 0 else ""), flush=True)
    else:
        res = []
        for st in range(args.starts):
            fam = args.family if args.family != "any" else rng.choice(list(fb_lat.FAMILIES))
            B = np.eye(3) if FIXLAT else fb_lat.FAMILIES[fam] @ (np.eye(3) + 0.1 * rng.normal(size=(3, 3)))
            C = rng.random((args.m, 3))
            r = np.full(args.m, rng.uniform(0.2, 0.5)) if args.equal else rng.uniform(0.2, 0.5, args.m)
            print(f"[start {st}] m={args.m} {kind} family {fam}", flush=True)
            B, C, r, worst = run(B, C, r, args)
            save(f"results/fewballs/jl-{args.tag}-{kind}-m{args.m}-s{st}.json", B, C, r,
                 f"fb_latslp {args.tag} {kind} m={args.m} start {st} float worst {worst:.3e} (|Bp|^2 <= {args.r2})")
            print(f"  -> worst {worst:+.4e}" + ("  CANDIDATE (float)" if worst < 0 else ""), flush=True)
            res.append(worst)
        print(f"summary {kind} m={args.m}: best {min(res):+.4e}; all {sorted(round(x, 4) for x in res)}")
