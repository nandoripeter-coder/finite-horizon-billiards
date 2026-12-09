"""Place the coset shifts BY DESIGN against the collapse hyperplanes.

Diagnosis behind this file (see results/):
For a rank-1 rule L = {j(1,k1,k2)/M}, a direction n with  M | n.(1,k1,k2)  is a "collapse"
direction: every one of the M rule points has the SAME value of <c,n> mod 1.  With c cosets
the whole configuration then shows only c distinct values in that direction, so the 1-D gap is
huge and the line conditions at large |p| inside n^perp fail.  Measured at M=53, k=(18,31),
n=(0,1,-4): 2 distinct values out of 106 points, maxgap 0.702.

These are exactly Zaremba's bad hyperplanes.  Two levers:
  * choose (k1,k2) with a large figure of merit  -> pushes collapse directions to large |n|;
  * choose the shifts so the c values are EQUALLY SPACED in every collapse direction
    -> gap 1/c instead of whatever a random shift gives.
Both matter; random shifts waste the more important one.  (At M=53 the random shift gave
<t,n> = 0.702 where 0.5 bisects: 40% of the gap thrown away.)

A single shift cannot bisect every collapse direction simultaneously, so we minimise the
worst normalised gap over all collapse directions of bounded height.
"""

import math
import random

from horizon3d_v2 import dot, primitive_vecs


def collapse_dirs(M, k1, k2, hmax=12.0):
    """Primitive n with M | n.(1,k1,k2) -- the directions where the rule degenerates."""
    return [n for n in primitive_vecs(hmax) if (n[0] + k1 * n[1] + k2 * n[2]) % M == 0]


def figure_of_merit(M, k1, k2, hmax=12.0):
    col = collapse_dirs(M, k1, k2, hmax)
    return min((math.sqrt(dot(n, n)) for n in col), default=float("inf"))


def shift_cost(shifts, col):
    """Worst normalised 1-D gap over collapse directions, for shifts (t_1..t_{c-1}), t_0 = 0."""
    worst = 0.0
    for n in col:
        vals = sorted({0.0} | {dot(t, n) % 1.0 for t in shifts})
        if len(vals) == 1:
            return float("inf")
        gap = max(max(vals[i + 1] - vals[i] for i in range(len(vals) - 1)),
                  vals[0] + 1.0 - vals[-1])
        worst = max(worst, gap / math.sqrt(dot(n, n)))
    return worst


def optimise_shifts(M, k1, k2, c, tries=40000, refine=3000, hmax=12.0, seed=0):
    """Random restart + local refinement on the collapse-direction objective."""
    rng = random.Random(seed)
    col = collapse_dirs(M, k1, k2, hmax)
    if not col:
        return None, 0.0, col
    best, bc = None, float("inf")
    for _ in range(tries):
        s = [tuple(rng.random() for _ in range(3)) for _ in range(c - 1)]
        v = shift_cost(s, col)
        if v < bc:
            best, bc = s, v
    step = 0.05
    for _ in range(refine):
        i = rng.randrange(len(best))
        s = [list(t) for t in best]
        j = rng.randrange(3)
        s[i][j] = (s[i][j] + rng.gauss(0, step)) % 1.0
        s = [tuple(t) for t in s]
        v = shift_cost(s, col)
        if v < bc:
            best, bc = s, v
            step *= 0.99
    return best, bc, col
