/-
  d = 4, layer 1: the arithmetic core of the covering certificate.

  WHAT IS CHECKED.  For a direction `p ∈ ℤ⁴` and integer vectors `w0, w1, w2` with
  `det [p | w0 w1 w2] ≠ 0`, a point of the cell is `W s = s0 w0 + s1 w1 + s2 w2`, `s ∈ [0,1]³`.
  The certificate is an octree over `s`.  A leaf names a ball `i` and a lift `m ∈ ℤ³`, i.e. the
  translated ball with centre `c_i / D + W m`, and is accepted iff at each of the 8 corners `s` of
  its box, with `V = L·(W s) − L·(c_i/D + W m)` (an integer vector, `L = D · 2^depth`),

      rd² · (|p|² |V|² − (V·p)²)  <  |p|² · rn² · L²,

  which says that the squared distance from the line `W s + ℝ p` to the centre is less than
  `(rn/rd)²`.  Exactly the test of `code/certify4d.py` (`covered_exact`).

  Compared with d = 3 (`Horizon/Check.lean`) there is no projected Gram matrix and no site
  coordinates: the test is the distance from a line to a point, written in ℤ⁴.  Unimodularity of
  `[p | W]` is not needed either -- `det ≠ 0` makes `p, w0, w1, w2` a real basis, and integer
  shifts of `s` are integer translations of the line.

  As in d = 3, everything is `List`/structural recursion so that `decide +kernel` reduces it.
-/

namespace Horizon.D4

/-- An integer 4-vector. -/
structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving Repr, DecidableEq

@[inline] def dot (u v : V4) : Int := u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d

/-- `det` of the 3 × 3 matrix with rows `(x0,x1,x2), (y0,y1,y2), (z0,z1,z2)`. -/
@[inline] def det3 (x0 x1 x2 y0 y1 y2 z0 z1 z2 : Int) : Int :=
  x0 * (y1 * z2 - y2 * z1) - x1 * (y0 * z2 - y2 * z0) + x2 * (y0 * z1 - y1 * z0)

/-- `det` of the 4 × 4 matrix with rows `u, v, w, x`, by expansion along the first row. -/
def det4 (u v w x : V4) : Int :=
  u.a * det3 v.b v.c v.d w.b w.c w.d x.b x.c x.d
  - u.b * det3 v.a v.c v.d w.a w.c w.d x.a x.c x.d
  + u.c * det3 v.a v.b v.d w.a w.b w.d x.a x.b x.d
  - u.d * det3 v.a v.b v.c w.a w.b w.c x.a x.b x.c

/-- A ball: centre `c / D` with `c` an integer vector, radius `rn / rd`. -/
structure Ball where
  c  : V4
  rn : Int
  rd : Int
deriving Repr

/-- The octree over `[0,1]³`.  `leaf i m0 m1 m2`: the current box lies (along `p`) inside ball `i`
translated by `m0 w0 + m1 w1 + m2 w2`.  Children of a node are in the order of
`itertools.product((0,1), repeat=3)`: `c_{d0 d1 d2}` is the child at offset `(d0, d1, d2)`. -/
inductive Cert where
  | leaf (i : Nat) (m0 m1 m2 : Int) : Cert
  | node (c000 c001 c010 c011 c100 c101 c110 c111 : Cert) : Cert
deriving Repr

/-- Data for one direction. -/
structure Dir where
  p : V4
  w0 : V4
  w1 : V4
  w2 : V4
  cert : Cert

/-- `s0 w0 + s1 w1 + s2 w2`. -/
@[inline] def comb (w0 w1 w2 : V4) (s0 s1 s2 : Int) : V4 :=
  ⟨w0.a * s0 + w1.a * s1 + w2.a * s2, w0.b * s0 + w1.b * s1 + w2.b * s2,
   w0.c * s0 + w1.c * s1 + w2.c * s2, w0.d * s0 + w1.d * s1 + w2.d * s2⟩

/-- One corner.  The box has resolution `twoK = 2^k`, the corner is `(s0,s1,s2)/twoK`, the ball
centre is `b.c / D + W m`.  Over the common denominator `L = D · twoK`:
`V = D·(W s) − (twoK · b.c + L · W m)`. -/
@[inline] def cornerOk (D : Int) (p w0 w1 w2 : V4) (b : Ball) (m0 m1 m2 twoK s0 s1 s2 : Int) : Bool :=
  let L := D * twoK
  let ws := comb w0 w1 w2 s0 s1 s2
  let wm := comb w0 w1 w2 m0 m1 m2
  let V : V4 := ⟨D * ws.a - (twoK * b.c.a + L * wm.a), D * ws.b - (twoK * b.c.b + L * wm.b),
                 D * ws.c - (twoK * b.c.c + L * wm.c), D * ws.d - (twoK * b.c.d + L * wm.d)⟩
  let pp := dot p p
  let vp := dot V p
  decide (b.rd * b.rd * (pp * dot V V - vp * vp) < pp * (b.rn * b.rn) * (L * L))

/-- All eight corners of the box `lo / twoK + [0, 1/twoK]³`. -/
def leafOk (D : Int) (p w0 w1 w2 : V4) (b : Ball) (m0 m1 m2 twoK l0 l1 l2 : Int) : Bool :=
  cornerOk D p w0 w1 w2 b m0 m1 m2 twoK l0 l1 l2
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK l0 l1 (l2 + 1)
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK l0 (l1 + 1) l2
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK l0 (l1 + 1) (l2 + 1)
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK (l0 + 1) l1 l2
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK (l0 + 1) l1 (l2 + 1)
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK (l0 + 1) (l1 + 1) l2
  && cornerOk D p w0 w1 w2 b m0 m1 m2 twoK (l0 + 1) (l1 + 1) (l2 + 1)

/-- Walk the octree; the box is `lo / twoK + [0, 1/twoK]³`. -/
def walk (D : Int) (balls : List Ball) (p w0 w1 w2 : V4) :
    Cert → Int → Int → Int → Int → Nat → Bool
  | .leaf i m0 m1 m2, l0, l1, l2, twoK, _ =>
      match balls[i]? with
      | some b => leafOk D p w0 w1 w2 b m0 m1 m2 twoK l0 l1 l2
      | none => false
  | .node c000 c001 c010 c011 c100 c101 c110 c111, l0, l1, l2, twoK, fuel =>
      match fuel with
      | 0 => false
      | fuel + 1 =>
        let a0 := 2 * l0; let a1 := 2 * l1; let a2 := 2 * l2; let t := 2 * twoK
        walk D balls p w0 w1 w2 c000 a0 a1 a2 t fuel
        && walk D balls p w0 w1 w2 c001 a0 a1 (a2 + 1) t fuel
        && walk D balls p w0 w1 w2 c010 a0 (a1 + 1) a2 t fuel
        && walk D balls p w0 w1 w2 c011 a0 (a1 + 1) (a2 + 1) t fuel
        && walk D balls p w0 w1 w2 c100 (a0 + 1) a1 a2 t fuel
        && walk D balls p w0 w1 w2 c101 (a0 + 1) a1 (a2 + 1) t fuel
        && walk D balls p w0 w1 w2 c110 (a0 + 1) (a1 + 1) a2 t fuel
        && walk D balls p w0 w1 w2 c111 (a0 + 1) (a1 + 1) (a2 + 1) t fuel

/-- Check one direction: `[p | W]` is a real basis and every leaf passes. -/
def checkDir (D : Int) (balls : List Ball) (d : Dir) : Bool :=
  decide (det4 d.p d.w0 d.w1 d.w2 ≠ 0)
  && walk D balls d.p d.w0 d.w1 d.w2 d.cert 0 0 0 1 64

/-! ### Splitting a certificate into modules

A single `decide +kernel` over a 35 000-leaf octree was OOM-killed at 3.5 GB.  The tree is therefore
cut into subtrees, each checked in its own module, and glued back here.  These two lemmas are the
only glue: they are the defining equations of `walk` and `checkDir`, read as implications. -/

theorem walk_node_of {D : Int} {balls : List Ball} {p w0 w1 w2 : V4}
    {c000 c001 c010 c011 c100 c101 c110 c111 : Cert} {l0 l1 l2 t : Int} {n : Nat}
    (h000 : walk D balls p w0 w1 w2 c000 (2 * l0) (2 * l1) (2 * l2) (2 * t) n = true)
    (h001 : walk D balls p w0 w1 w2 c001 (2 * l0) (2 * l1) (2 * l2 + 1) (2 * t) n = true)
    (h010 : walk D balls p w0 w1 w2 c010 (2 * l0) (2 * l1 + 1) (2 * l2) (2 * t) n = true)
    (h011 : walk D balls p w0 w1 w2 c011 (2 * l0) (2 * l1 + 1) (2 * l2 + 1) (2 * t) n = true)
    (h100 : walk D balls p w0 w1 w2 c100 (2 * l0 + 1) (2 * l1) (2 * l2) (2 * t) n = true)
    (h101 : walk D balls p w0 w1 w2 c101 (2 * l0 + 1) (2 * l1) (2 * l2 + 1) (2 * t) n = true)
    (h110 : walk D balls p w0 w1 w2 c110 (2 * l0 + 1) (2 * l1 + 1) (2 * l2) (2 * t) n = true)
    (h111 : walk D balls p w0 w1 w2 c111 (2 * l0 + 1) (2 * l1 + 1) (2 * l2 + 1) (2 * t) n = true) :
    walk D balls p w0 w1 w2 (.node c000 c001 c010 c011 c100 c101 c110 c111) l0 l1 l2 t (n + 1)
      = true := by
  simp only [walk, h000, h001, h010, h011, h100, h101, h110, h111, Bool.and_self]

theorem checkDir_of {D : Int} {balls : List Ball} {d : Dir}
    (hdet : det4 d.p d.w0 d.w1 d.w2 ≠ 0)
    (hw : walk D balls d.p d.w0 d.w1 d.w2 d.cert 0 0 0 1 64 = true) :
    checkDir D balls d = true := by
  simp [checkDir, hdet, hw]

end Horizon.D4
