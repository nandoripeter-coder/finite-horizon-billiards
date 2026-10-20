"""Emit Lean data for Horizon.LBEq5 from the fb_lbl.py trees.

The global tree: root box, three forced splits of coordinate 2 (c1z) at the midpoints give the 8 slices
(results/lbl/s{k}.tree).  Every subtree with <= CH leaves becomes a chunk
    def t_K : T := ...            theorem g_K : Good box_K := good_of_check t_K box_K (by decide)
and every larger node a skeleton theorem
    theorem g_P : Good box_P := good_split box_P d m g_L g_R
Chunks are grouped into modules of about MOD leaves (lean/Horizon/LBEq5/D/Mxxx.lean); the skeleton goes to
lean/Horizon/LBEq5/Root.lean, ending in  theorem good_root : Good root.

    python3 -u code/lbl_emit.py [CH] [MOD] [slices...]
(slices not given are all 8; a missing slice tree aborts.)
"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))
import os
import sys

sys.setrecursionlimit(100000)
S = 1 << 40
PROJ = os.environ.get("PROJ", "LBEq5")            # LBEq5 (equal radii, 4 balls) or LB4 (any radii, 3 balls)
LEAN = f"{ROOT}/lean/Horizon/{PROJ}"
RES = {"LBEq5": "lbl", "LB4": "lb4l"}[PROJ]
CH = int(sys.argv[1]) if len(sys.argv) > 1 else 500
MOD = int(sys.argv[2]) if len(sys.argv) > 2 else 2000


class Node:
    __slots__ = ("kind", "args", "d", "l", "r", "leaves")


def parse(lines, pos=0):
    toks = lines[pos].split()
    nd = Node()
    if toks[0] == "N":
        nd.kind = "N"; nd.d = int(toks[1])
        nd.l, pos = parse(lines, pos + 1)
        nd.r, pos = parse(lines, pos)
        nd.leaves = nd.l.leaves + nd.r.leaves
        return nd, pos
    if toks[0] == "X":
        raise SystemExit("tree contains a STUCK leaf X")
    nd.kind = toks[0]; nd.args = [int(t) for t in toks[1:]]; nd.leaves = 1
    return nd, pos + 1


def lean_int(v):
    return f"({v})" if v < 0 else str(v)


def term(nd):
    """Lean term of a subtree (iterative-safe for depth <= ~100)."""
    if nd.kind == "N":
        return f"(.node {nd.d} {term(nd.l)} {term(nd.r)})"
    if nd.kind == "O":
        return ".ord"
    if nd.kind == "S":
        return ".sym"
    if nd.kind == "R":
        return ".rord"
    if nd.kind == "P":
        return "(.pair " + " ".join(lean_int(a) for a in nd.args) + ")"
    if nd.kind == "H":
        return "(.hole " + " ".join(lean_int(a) for a in nd.args) + ")"
    raise ValueError(nd.kind)


def box_lean(lo, hi):
    return "⟨[" + ", ".join(lean_int(x) for x in lo) + "], [" + ", ".join(lean_int(x) for x in hi) + "]⟩"


def root_box():
    if PROJ == "LB4":
        return [0] * 9, [S // 2] * 3 + [S] * 3 + [S // 2] * 3
    return [0] * 9, [S // 2] * 3 + [S] * 6


def slice_box(k):
    lo, hi = root_box()
    for depth in range(3):                      # forced splits of coordinate 2, bit by bit (MSB first)
        m = (lo[2] + hi[2]) // 2
        if (k >> (2 - depth)) & 1:
            lo[2] = m
        else:
            hi[2] = m
    return lo, hi


def emit_slice(k):
    """Modules D/S{k}M{i}.lean (chunks) and S{k}.lean (skeleton, theorem slice{k} : Good box)."""
    chunks, skel, counter = [], [], [0]

    def walk(nd, lo, hi):
        name = f"s{k}g{counter[0]}"; counter[0] += 1
        if nd.leaves <= CH or nd.kind != "N":
            chunks.append((name, (lo, hi), term(nd), nd.leaves))
            return name
        d = nd.d; m = (lo[d] + hi[d]) // 2
        h1 = list(hi); h1[d] = m
        l2 = list(lo); l2[d] = m
        a = walk(nd.l, lo, h1)
        b = walk(nd.r, l2, hi)
        skel.append(f"theorem {name} : Good {box_lean(lo, hi)} :=\n  good_split _ {d} {m} {a} {b}\n")
        return name

    tree = [t for t in open(f"{ROOT}/results/{RES}/s{k}.tree").read().split("\n") if t.strip()]
    nd, pos = parse(tree)
    assert pos == len(tree), (k, pos, len(tree))
    lo, hi = slice_box(k)
    top = walk(nd, lo, hi)
    os.makedirs(f"{LEAN}/D", exist_ok=True)
    mods, cur, cnt = [], [], 0
    for c in chunks:
        cur.append(c); cnt += c[3]
        if cnt >= MOD:
            mods.append(cur); cur, cnt = [], 0
    if cur:
        mods.append(cur)
    # data modules import only the checker (no Mathlib): small memory, kernel-checked equations
    hdr = f"import Horizon.{PROJ}.Check\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnamespace Horizon.{PROJ}\n\n"
    for i, mod in enumerate(mods):
        with open(f"{LEAN}/D/S{k}M{i}.lean", "w") as f:
            f.write(hdr)
            for name, (blo, bhi), t, nl in mod:
                f.write(f"-- {nl} leaves\ndef t_{name} : T :=\n  {t}\n\n")
                f.write(f"theorem c_{name} : check {box_lean(blo, bhi)} t_{name} = true := by decide +kernel\n\n")
            f.write(f"end Horizon.{PROJ}\n")
    with open(f"{LEAN}/S{k}.lean", "w") as f:
        f.write(f"import Horizon.{PROJ}.Sound\n")
        for i in range(len(mods)):
            f.write(f"import Horizon.{PROJ}.D.S{k}M{i}\n")
        f.write(f"\nset_option maxRecDepth 100000\n\nnamespace Horizon.{PROJ}\n\n")
        for name, (blo, bhi), t, nl in chunks:
            f.write(f"theorem {name} : Good {box_lean(blo, bhi)} := good_of_check t_{name} _ c_{name}\n")
        f.write("\n")
        f.write("".join(skel))
        f.write(f"\ntheorem slice{k} : Good {box_lean(lo, hi)} := {top}\n\nend Horizon.{PROJ}\n")
    print(f"slice {k}: {len(chunks)} chunks, {len(mods)} modules, {len(skel)} skeleton theorems, "
          f"{sum(c[3] for c in chunks)} leaves", flush=True)


def emit_root():
    with open(f"{LEAN}/Root.lean", "w") as f:
        for k in range(8):
            f.write(f"import Horizon.{PROJ}.S{k}\n")
        f.write(f"\nnamespace Horizon.{PROJ}\n\n")
        names = {}
        def top(lo, hi, depth, k0):
            if depth == 3:
                return f"slice{k0}"
            m = (lo[2] + hi[2]) // 2
            h1 = list(hi); h1[2] = m
            l2 = list(lo); l2[2] = m
            a = top(lo, h1, depth + 1, k0)
            b = top(l2, hi, depth + 1, k0 + (4 >> depth))
            name = f"top{depth}_{k0}"
            f.write(f"theorem {name} : Good {box_lean(lo, hi)} :=\n  good_split _ 2 {m} {a} {b}\n\n")
            return name
        lo, hi = root_box()
        r = top(lo, hi, 0, 0)
        f.write(f"theorem good_root : Good root := {r}\n\nend Horizon.{PROJ}\n")


def main():
    args = sys.argv[3:]
    if args == ["root"]:
        emit_root(); return
    for k in [int(a) for a in args]:
        emit_slice(k)


if __name__ == "__main__":
    main()
