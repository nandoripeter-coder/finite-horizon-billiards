"""Re-emit the plane margin certificates of Skel8 as split octree modules (S<dn>/M<j>/{Head,S*,Main}.lean),
and point the Hyp modules at them.  usage: d4_emit_margins.py"""
import os
import re
import shutil
import numpy as np
import d4_emit_skel as E
import d4_emit_lean as EL
from certify4d import certify

LEAN = E.LEAN


def emit_split(src, outdir, Q, BALLSMOD, p, maxd=24):
    res = certify(src, p, maxdepth=maxd, record=True)
    assert res["ok"], (p, res["reason"])
    rec, W = res["rec"], res["W"]
    w = [[W[r][c] for r in range(4)] for c in range(3)]
    if os.path.isdir(outdir):
        shutil.rmtree(outdir)
    os.makedirs(outdir)
    hdr = E.HDR
    with open(f"{outdir}/Head.lean", "w") as f:
        f.write(hdr + f"import {BALLSMOD}\n\nnamespace {Q}\nopen Horizon.D4 {BALLSMOD.rsplit('.', 1)[0]}\n\n"
                f"def p : V4 := {EL.v4(p)}\ndef w0 : V4 := {EL.v4(w[0])}\ndef w1 : V4 := {EL.v4(w[1])}\n"
                f"def w2 : V4 := {EL.v4(w[2])}\n\nend {Q}\n")
    memo, subs, main_defs, cnt = {}, [], [], [0]
    NSB = BALLSMOD.rsplit('.', 1)[0]

    def build(depth, lo):
        n = EL.count(rec, depth, lo, memo)
        cnt[0] += 1
        name = f"t{cnt[0]}"
        stmt = f"walk D balls p w0 w1 w2 {name} {lo[0]} {lo[1]} {lo[2]} {2 ** depth} {64 - depth} = true"
        if n <= EL.LIM:
            body = EL.tree(rec, depth, lo, maxd)
            if n <= EL.SMALL:
                main_defs.append(f"def {name} : Cert := {body}\ntheorem {name}_ok : {stmt} := by decide +kernel\n")
            else:
                subs.append(name)
                with open(f"{outdir}/S{name}.lean", "w") as f:
                    f.write(hdr + f"import {Q}.Head\n\nnamespace {Q}\nopen Horizon.D4 {NSB}\n\n"
                            f"set_option maxRecDepth 100000\n\ndef {name} : Cert := {body}\n\n"
                            f"theorem {name}_ok : {stmt} := by decide +kernel\n\nend {Q}\n")
            return name
        kids = [build(depth + 1, EL.kid(lo, d)) for d in EL.CHILD]
        main_defs.append(f"def {name} : Cert := .node {' '.join(kids)}\n"
                         f"theorem {name}_ok : {stmt} :=\n  walk_node_of {' '.join(c + '_ok' for c in kids)}\n")
        return name

    root = build(0, (0, 0, 0))
    with open(f"{outdir}/Main.lean", "w") as f:
        f.write(hdr + f"import {Q}.Head\nimport Horizon.D4.Sound\n" + "".join(f"import {Q}.S{s}\n" for s in subs)
                + f"\nnamespace {Q}\nopen Horizon.D4 {NSB}\n\nset_option maxRecDepth 100000\n\n"
                + "\n".join(main_defs)
                + f"\ndef dir : Dir := ⟨p, w0, w1, w2, {root}⟩\n\n"
                + f"theorem dir_ok : checkDir D balls dir = true :=\n  checkDir_of (by decide) {root}_ok\n\nend {Q}\n")
    return res["leaves"], len(subs)


def main():
    mapping = {}
    for d in sorted(x for x in os.listdir(LEAN) if re.fullmatch(r"S\d+", x)):
        dn = int(d[1:])
        src = f"/tmp/skel-dn{dn}.npz"
        z8 = np.load(E.SKEL)
        np.savez(src, C=z8["C"], rad=np.round(z8["rad"] - dn / 1000, 4))
        for fnm in sorted(os.listdir(f"{LEAN}/{d}")):
            m = re.fullmatch(r"P(\d+)\.lean", fnm)
            if not m:
                continue
            j = int(m.group(1))
            txt = open(f"{LEAN}/{d}/{fnm}").read()
            p = tuple(int(x) for x in re.search(r"def m\d+ : Dir := ⟨⟨([^⟩]*)⟩", txt).group(1)
                      .replace("(Int.negSucc ", "-(1+").replace(")", ")").split(", ")
                      for x in [None]) if False else None
            pv = re.search(r"def m\d+ : Dir := ⟨⟨([^⟩]*)⟩", txt).group(1)
            vals = []
            for tok in pv.split(", "):
                mm = re.fullmatch(r"\(Int\.negSucc (\d+)\)", tok)
                vals.append(-int(mm.group(1)) - 1 if mm else int(tok))
            Q = f"{E.P8}.{d}.M{j}"
            leaves, nsub = emit_split(src, f"{LEAN}/{d}/M{j}", Q, f"{E.P8}.{d}.Balls", tuple(vals))
            os.remove(f"{LEAN}/{d}/{fnm}")
            mapping[f"{E.P8}.{d}.m{j}"] = (f"{Q}.dir", f"{Q}.Main")
            print(d, j, vals, leaves, nsub, flush=True)
    for fnm in os.listdir(LEAN):
        if not fnm.startswith("Hyp"):
            continue
        t = open(f"{LEAN}/{fnm}").read()
        t = re.sub(r"import Horizon\.D4\.Skel8\.S\d+\.P\d+\n", "", t)
        used = set()
        for old, (new, mod) in mapping.items():
            if old in t:
                t = re.sub(re.escape(old) + r"(?!\d)", new, t)
                used.add(mod)
        imp = "".join(f"import {m}\n" for m in sorted(used))
        t = t.replace(f"import {E.P8}.Open\n", imp + f"import {E.P8}.Open\n", 1)
        open(f"{LEAN}/{fnm}", "w").write(t)


if __name__ == "__main__":
    main()
