"""Continuation from a lattice-torus table towards the cube torus Z^3 (Q4 -> Q2 / Q3 -> Q1).

G_t = (1 - t) G_0 + t I (Gram matrices, positive definite for all t), B_t = chol(G_t)^T; at each step the lattice
is frozen (fb_latslp FIXLAT) and only the balls are re-polished from the previous step's solution, centres
carried in lattice coordinates. Reports the worst hole along the path; a negative value at t = 1 is a float
candidate on R^3/Z^3.
usage: lat_homotopy.py table.json [--equal] [--steps 10] [--kicks 2]"""
import argparse
import sys

import numpy as np

import fb_latslp as J  # noqa: E402
import fb_lat  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("start")
ap.add_argument("--equal", action="store_true")
ap.add_argument("--steps", type=int, default=10)
ap.add_argument("--kicks", type=int, default=2)
ap.add_argument("--r2", type=float, default=30.0)
ap.add_argument("--iters", type=int, default=150)
ap.add_argument("--rounds", type=int, default=3)
ap.add_argument("--tag", default="hom")
ap.add_argument("--seed", type=int, default=0)
a = ap.parse_args()
a.gap, a.kick_b, a.kick_c, a.verbose = 2e-5, 0.0, 0.03, False
J.FIXLAT = True
rng = np.random.default_rng(a.seed)
B, C, r, nm = J.load_any(a.start)
B, U = fb_lat.lll(fb_lat.normalise(B))
C = (C @ np.round(np.linalg.inv(U)).T) % 1
G0 = B.T @ B
print(f"[homotopy] {nm}: |G0 - I| = {np.abs(G0 - np.eye(3)).max():.4f}", flush=True)
for k in range(1, a.steps + 1):
    t = k / a.steps
    Gt = (1 - t) * G0 + t * np.eye(3)
    Bt = np.linalg.cholesky(Gt).T
    Bt, C, r, worst = J.run(Bt, C, r, a, rng=rng)
    print(f"  t={t:.2f}: worst {worst:+.4e}  r {np.round(r, 4)}", flush=True)
    J.save(f"results/fewballs/jl-{a.tag}-t{k:02d}.json", Bt, C, r,
           f"lat_homotopy {a.tag} t={t:.2f} from {a.start}: float worst {worst:.3e}")
print(f"  -> worst at Z^3 {worst:+.4e}" + ("  CANDIDATE (float) on Z^3" if worst < 0 else ""), flush=True)
