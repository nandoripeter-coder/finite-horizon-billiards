"""Few-balls programme, C3: emit the Lean DATA for a table, in the layout of the equal-radius
development, into lean/Horizon/<Ns>/.

    python3 -u code/fb_emit_lean.py results/fewballs/m8-D10k.json Few8

The table's balls B are given over a common denominator D.  S = the balls of radius >= rho
(fb_verify.index_set's choice), and the S-list in Lean carries them AT radius rho exactly, so
the equal-radius layer 4 applies to S verbatim; a transfer lemma lifts it to B.

Emitted (namespace Horizon.<Ns>):
  Data.lean         Deq, ballsEq (= S at rho), ballsB (the table), dirsFull (index set with
                    quadtree certificates against ballsB)
  Verify.lean       checkAll for ballsB, disjointness of ballsB, S-inside-B facts
  DenseData.lean    per normal |n|^2 <= NB: dmax and the residue table (D entries) for S
  CompleteData.lean completeness rows (n, u, v, dmax, amax, bmax) + complete_ok
  KeysData.lean     keyTree over the index set + keys_eq
and constants.json with every number the proof templates need.
"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))

import json
import math
import os
import sys
from fractions import Fraction as F
from math import isqrt

from certify import Plane, certify_tree  # noqa: E402
from emit_lean import emit_v3, emit_cert  # noqa: E402
from enumerate_exact import primitive_normals, kernel_basis, gauss_reduce_int, _dot  # noqa: E402
from fb_verify import load, index_set, check_disjoint  # noqa: E402
from emit_keys import build  # noqa: E402

LEANROOT = ROOT + "/lean/Horizon"


def v3m(t):
    return "(V3.mk " + " ".join(f"({x})" if x < 0 else str(x) for x in t) + ")"


def main(path, ns):
    cfg, C, R = load(path)
    D = math.lcm(*[x.denominator for c in C for x in c])
    ok, _ = check_disjoint(C, R)
    assert ok
    rho, S, P = index_set(C, R)
    RN, RD = rho.numerator, rho.denominator
    Sidx = [i for i in range(len(C)) if R[i] >= rho]
    assert [C[i] for i in Sidx] == S
    dirs = sorted(P)          # lexicographic: keys_eq needs the key tree order
    out = os.path.join(LEANROOT, ns)
    os.makedirs(out, exist_ok=True)
    cint = [tuple(int(x * D) for x in c) for c in C]
    K1 = 4 * RN * RN * D * D           # capOk / Q:  (2d+1)^2 RD^2 < K1 nn
    K2 = RD * RD
    K3 = D * D * RD * RD               # capNum = K3 nn^2
    NB = int(F(7, 12) / (rho * rho))   # normals |n|^2 <= NB  (12 rho^2 |n|^2 <= 7)
    while 12 * rho * rho * (NB + 1) <= 7:
        NB += 1
    while 12 * rho * rho * NB > 7:
        NB -= 1
    NL = 1                              # planar-large: 1/2 < rho |n|  <=>  RD^2 < 4 RN^2 nn
    while not (RD * RD < 4 * RN * RN * NL):
        NL += 1
    consts = dict(D=D, RN=RN, RD=RD, K1=K1, K2=K2, K3=K3, NB=NB, NL=NL, nS=len(S), nB=len(C),
                  ndirs=len(dirs), path=path)
    print(consts, flush=True)

    # ---------------- normals, dense and completeness rows (for S at rho)
    normals = [n for n in primitive_normals(rho) if _dot(n, n) <= NB]
    Sint = [cint[i] for i in Sidx]
    drows, crows = [], []
    for n in normals:
        nn = _dot(n, n)
        hs = [sum(c[i] * n[i] for i in range(3)) for c in Sint]
        tab, dmax = [], 0
        for k in range(D):
            best = None
            for j, h in enumerate(hs):
                m = round(F(h - k, D))
                d = abs(k - h + m * D)
                if best is None or d < best[0]:
                    best = (d, j, m)
            d, j, m = best
            dmax = max(dmax, d)
            tab.append((j, m))
        Q = K1 * nn - (2 * dmax + 1) ** 2 * K2
        assert Q > 0, ("k=2 / cap denominator fails", n, dmax)
        u, v = gauss_reduce_int(*kernel_basis(n))
        A, Cc = _dot(u, u), _dot(v, v)
        amax = isqrt(4 * K3 * nn * nn // (3 * A * Q)) + 1
        bmax = isqrt(4 * K3 * nn * nn // (3 * Cc * Q)) + 1
        assert 3 * A * (amax + 1) ** 2 * Q > 4 * K3 * nn * nn
        assert 3 * Cc * (bmax + 1) ** 2 * Q > 4 * K3 * nn * nn
        drows.append((n, dmax, tab))
        crows.append((n, u, v, dmax, amax, bmax))
    print(f"{len(normals)} normals |n|^2 <= {NB}; dmax per normal: "
          f"{[r[1] for r in drows]}; box cells {sum((2*a+1)*(2*b+1) for *_, a, b in crows)}",
          flush=True)
    # Lean's cap uses alpha = (2 dmax + 1)/(2D), slightly above the exact half-gap, so its caps can
    # admit directions the exact index set does not list: add them (they get certificates too).
    listed0 = set(dirs)
    for n, u, v, dmax, amax, bmax in crows:
        nn = _dot(n, n)
        Q = K1 * nn - (2 * dmax + 1) ** 2 * K2
        for a in range(-amax, amax + 1):
            for b in range(-bmax, bmax + 1):
                p = tuple(a * u[i] + b * v[i] for i in range(3))
                if p == (0, 0, 0) or _dot(p, p) * Q > K3 * nn * nn:
                    continue
                if math.gcd(math.gcd(p[0], p[1]), p[2]) != 1:
                    continue
                if p[0] > 0 or (p[0] == 0 and (p[1] > 0 or (p[1] == 0 and p[2] > 0))):
                    listed0.add(p)
    print(f"index set {len(dirs)} + {len(listed0) - len(dirs)} extra for Lean's provable caps", flush=True)
    dirs = sorted(listed0)
    # ---------------- Data.lean
    L = [f"/- GENERATED by code/fb_emit_lean.py from {path} -- do not edit. -/",
         "import Horizon.Check", "", f"namespace Horizon.{ns}", "",
         f"def Deq : Int := {D}", "",
         f"/-- S: the {len(S)} balls of radius >= rho, carried at radius rho = {RN}/{RD}. -/",
         "def ballsEq : List Ball := ["]
    L += [f"  ⟨{emit_v3(cint[i])}, {RN}, {RD}⟩" + ("," if k + 1 < len(Sidx) else "")
          for k, i in enumerate(Sidx)]
    L += ["]", "", f"/-- The table: {len(C)} balls. -/", "def ballsB : List Ball := ["]
    L += [f"  ⟨{emit_v3(cint[i])}, {R[i].numerator}, {R[i].denominator}⟩"
          + ("," if i + 1 < len(C) else "") for i in range(len(C))]
    L += ["]", ""]
    names, total = [], 0
    for idx, p in enumerate(dirs):
        pl = Plane(p)
        tree, n = certify_tree(pl, C, R, max_depth=18, window=2)
        assert tree is not None, p
        total += n
        body = []
        emit_cert(tree, body)
        nm = f"fdir{idx}"
        names.append(nm)
        L += [f"-- p = {p}, {n} leaves", f"def {nm} : Dir := ⟨{emit_v3(p)}, {emit_v3(pl.u)}, "
              f"{emit_v3(pl.v)},", "  " + "".join(body), "⟩", ""]
    L += ["def dirsFull : List Dir := [" + ", ".join(names) + "]", "", f"end Horizon.{ns}"]
    open(os.path.join(out, "Data.lean"), "w").write("\n".join(L) + "\n")
    print(f"Data.lean: {len(dirs)} directions, {total} leaves", flush=True)

    # ---------------- Verify.lean
    V = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/",
         "import Horizon.Disjoint", f"import Horizon.{ns}.Data", "",
         "set_option maxHeartbeats 4000000", "set_option maxRecDepth 40000", "",
         f"namespace Horizon.{ns}", ""]
    VSPLIT = int(os.environ.get("VSPLIT", "0"))      # >0: per-direction theorems in modules of VSPLIT (memory)
    if VSPLIT:
        K = (len(dirs) + VSPLIT - 1) // VSPLIT
        for k in range(K):
            VK = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/",
                  "import Horizon.Disjoint", f"import Horizon.{ns}.Data", "",
                  "set_option maxHeartbeats 4000000", "set_option maxRecDepth 40000", "",
                  f"namespace Horizon.{ns}", ""]
            VK += [f"theorem fdir{idx}_ok : checkDir Deq ballsB fdir{idx} = true := by decide"
                   for idx in range(k * VSPLIT, min((k + 1) * VSPLIT, len(dirs)))]
            VK += ["", f"end Horizon.{ns}"]
            open(os.path.join(out, f"Vdir{k}.lean"), "w").write("\n".join(VK) + "\n")
        V[1:1] = [f"import Horizon.{ns}.Vdir{k}" for k in range(K)]
    else:
        for idx in range(len(dirs)):
            V.append(f"theorem fdir{idx}_ok : checkDir Deq ballsB fdir{idx} = true := by decide")
    V += ["", "theorem checkAll_ok : checkAll Deq ballsB dirsFull = true := by",
          "  simp only [checkAll, dirsFull, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]",
          "  exact ⟨" + ", ".join(f"fdir{i}_ok" for i in range(len(dirs))) + "⟩", "",
          "theorem disjoint_okB : disjointOk Deq ballsB = true := by decide", "",
          "theorem cells_okB : ballsB.all (inCell Deq) = true := by decide",
          "theorem small_okB : ballsB.all smallR = true := by decide",
          "theorem centres_okB : centresOk ballsB = true := by decide",
          "theorem ballsB_pos : ∀ bl ∈ ballsB, 0 < bl.rn ∧ 0 < bl.rd := by decide", "",
          "/-- Every ball of S is a ball of B shrunk: same centre, radius at most B's. -/",
          "theorem S_in_B : ballsEq.all (fun s => ballsB.any (fun b =>",
          "    b.c == s.c && decide (s.rn * b.rd ≤ b.rn * s.rd))) = true := by decide", "",
          f"end Horizon.{ns}"]
    open(os.path.join(out, "Verify.lean"), "w").write("\n".join(V) + "\n")

    # Python-side replay of the completeness claim (the kernel re-decides it)
    listed = set(dirs)
    for n, u, v, dmax, amax, bmax in crows:
        nn = _dot(n, n)
        Q = K1 * nn - (2 * dmax + 1) ** 2 * K2
        for a in range(-amax, amax + 1):
            for b in range(-bmax, bmax + 1):
                p = tuple(a * u[i] + b * v[i] for i in range(3))
                if p == (0, 0, 0) or _dot(p, p) * Q > K3 * nn * nn:
                    continue
                if math.gcd(math.gcd(p[0], p[1]), p[2]) != 1:
                    continue
                q = p if (p[0] > 0 or (p[0] == 0 and (p[1] > 0 or (p[1] == 0 and p[2] > 0)))) else None
                if q is None:
                    continue
                assert q in listed, ("completeness would fail at", n, q)
    DD = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/",
          f"import Horizon.{ns}.Data", "", f"namespace Horizon.{ns}", "",
          "set_option maxRecDepth 100000", "",
          "def denseChunk0 : List (V3 × Int × List (Nat × Int)) := ["]
    for j, (n, dmax, tab) in enumerate(drows):
        # negative literals as Int.negSucc: `(-1 : Int)` elaborates through `Neg`, which made a
        # 10000-entry row take > 20 min to elaborate instead of 25 s
        t = ", ".join(f"({a}, {b})" if b >= 0 else f"({a}, Int.negSucc {-b-1})" for a, b in tab)
        DD.append(f"  ({emit_v3(n)}, {dmax}, [{t}])" + ("," if j + 1 < len(drows) else ""))
    DD += ["]", "", "def denseChunks : List (List (V3 × Int × List (Nat × Int))) := [denseChunk0]",
           "", f"end Horizon.{ns}"]
    open(os.path.join(out, "DenseData.lean"), "w").write("\n".join(DD) + "\n")
    CROWS = [f"  CRow.mk {v3m(n)} {v3m(u)} {v3m(v)} {dmax} {amax} {bmax}" for (n, u, v, dmax, amax, bmax) in crows]
    CSPLIT = int(os.environ.get("CSPLIT", "10"))
    if len(CROWS) <= 4 * CSPLIT:
        CD = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/",
              f"import Horizon.{ns}.CompleteEnum", "", f"namespace Horizon.{ns}", "",
              "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
              "def cRowChunk0 : List CRow := ["]
        CD += [",\n".join(CROWS)]
        CD += ["]", "", "def cRowChunks : List (List CRow) := [cRowChunk0]", "",
               "theorem complete_ok : cRowChunks.all completeOn = true := by decide +kernel", "",
               "#print axioms complete_ok", "", f"end Horizon.{ns}"]
    else:
        # one kernel `decide` over all rows was OOM-killed at 3 GB (Fcc24, 160 rows): one module per chunk,
        # so each kernel check runs in its own Lean process
        K = (len(CROWS) + CSPLIT - 1) // CSPLIT
        for k in range(K):
            CK = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/",
                  f"import Horizon.{ns}.CompleteEnum", "", f"namespace Horizon.{ns}", "",
                  "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
                  f"def cRowChunk{k} : List CRow := [", ",\n".join(CROWS[k * CSPLIT:(k + 1) * CSPLIT]), "]", "",
                  f"theorem cchunk_ok{k} : completeOn cRowChunk{k} = true := by decide +kernel", "",
                  f"end Horizon.{ns}"]
            open(os.path.join(out, f"CompleteData{k}.lean"), "w").write("\n".join(CK) + "\n")
        CD = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/"]
        CD += [f"import Horizon.{ns}.CompleteData{k}" for k in range(K)]
        CD += ["", f"namespace Horizon.{ns}", "",
               "def cRowChunks : List (List CRow) := [" + ", ".join(f"cRowChunk{k}" for k in range(K)) + "]", "",
               "theorem complete_ok : cRowChunks.all completeOn = true := by",
               "  simp only [cRowChunks, List.all_cons, List.all_nil, Bool.and_true, "
               + ", ".join(f"cchunk_ok{k}" for k in range(K)) + "]", "",
               "#print axioms complete_ok", "", f"end Horizon.{ns}"]
    open(os.path.join(out, "CompleteData.lean"), "w").write("\n".join(CD) + "\n")
    keys = sorted(dirs)
    KD = [f"/- GENERATED by code/fb_emit_lean.py -- do not edit. -/",
          "import Horizon.Keys", f"import Horizon.{ns}.Data", "", f"namespace Horizon.{ns}", "",
          "set_option maxRecDepth 100000", "",
          f"def keyTree : KT := {build(keys)}", ""]
    KD += [f"end Horizon.{ns}"]
    open(os.path.join(out, "KeysData.lean"), "w").write("\n".join(KD) + "\n")
    json.dump(consts, open(os.path.join(out, "constants.json"), "w"), indent=1)
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
