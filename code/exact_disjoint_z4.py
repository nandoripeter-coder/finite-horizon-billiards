"""EXACT disjointness of a rational Z^4 table (centres k/DEN, radii m/RDEN; DEN, RDEN from env): for every pair
(including a ball and its own translates) and every integer translate n with a float-close image, check
|DEN*(c_i - c_j) + DEN*n|^2 * RDEN^2 > (m_i + m_j)^2 * DEN^2 in Python integers (open balls; equality fails).
Float only proposes the candidate pairs (generous window); every decision is integer.

    DEN=1000000 RDEN=1000000 python3 code/exact_disjoint_z4.py <table.npz>
"""
import itertools
import os
import sys

import numpy as np

DEN, RDEN = int(os.environ["DEN"]), int(os.environ["RDEN"])
z = np.load(sys.argv[1]); C, R = z["C"], z["rad"]
ci = np.rint(C * DEN).astype(np.int64); mi = np.floor(R * RDEN + 1e-9).astype(np.int64)
assert np.abs(C * DEN - ci).max() < 1e-6 and np.abs(R * RDEN - mi).max() < 1e-6, "not on the grid"
m = len(C)
checked = 0; worst = None
for i in range(m):
    for j in range(i, m):
        d = C[i] - C[j]
        base = -np.round(d)
        for o in itertools.product((-1, 0, 1), repeat=4):
            n = base + np.array(o)
            if i == j and not n.any():
                continue
            v = d + n
            if np.sqrt((v ** 2).sum()) - R[i] - R[j] > 0.05:        # far apart with a huge float margin
                continue
            V = [int(ci[i][k] - ci[j][k] + DEN * int(n[k])) for k in range(4)]
            lhs = sum(x * x for x in V) * RDEN * RDEN
            rhs = int(mi[i] + mi[j]) ** 2 * DEN * DEN
            checked += 1
            if lhs <= rhs:
                print("OVERLAP", i, j, n, flush=True); sys.exit(1)
            gap = (lhs - rhs) / (DEN * DEN * RDEN * RDEN)
            worst = gap if worst is None else min(worst, gap)
print(f"EXACT DISJOINT: {m} balls, {checked} close pairs checked in integers; min (|d|^2 - (r_i+r_j)^2) = {worst:.3e}")
