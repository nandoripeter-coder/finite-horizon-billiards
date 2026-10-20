/-
  Layer 1 of the formalisation: the arithmetic core of the covering certificate.

  WHAT THIS FILE IS.  For each direction `p` the certificate claims that the projected balls
  cover a fundamental cell of the projected lattice `L = π_p(ℤ³)`.  This file defines a Bool-valued
  checker for that claim and nothing else; the geometry that makes the claim mean something --
  that a ball is convex, so four corners suffice, and that covering every cell of `L` covers the
  plane -- is layer 2 and is not attempted here.

  THREE DESIGN DECISIONS, all aimed at the kernel.

  1. INTEGERS ONLY.  Coordinates in the projected plane are taken in the basis `π_p u, π_p v`
     rather than an orthonormal one.  That basis has a RATIONAL Gram matrix, and multiplying it
     by `pp = ⟪p,p⟫` clears the denominator:

         A = ⟪u,u⟫·pp - ⟪u,p⟫²,   B = ⟪u,v⟫·pp - ⟪u,p⟫⟪v,p⟫,   C = ⟪v,v⟫·pp - ⟪v,p⟫²

     are integers, and `|x·π_p u + y·π_p v|² = (A x² + 2B x y + C y²)/pp`.  Every test below is
     therefore a comparison of two integers.  No rationals, no square roots, no division.

  NOTE ON `List` vs `Array`: everything here uses `List`.  `Array` looks like the better data
  structure and it is, for compiled code -- but `Array.map` and `Array.get?` are implemented with
  loops the KERNEL cannot unfold, so `decide` gets stuck on them (silently, in the form of a
  `sorryAx` in the axiom list).  `List` operations are structurally recursive and reduce.

  2. A QUADTREE, NOT A LIST OF BOXES.  A flat list of boxes covers the cell only if the boxes
     tile it, which is an extra obligation quadratic in their number.  A quadtree over the unit
     cell tiles it by construction, so only the leaves need checking and layer 2 gets the tiling
     from the recursion.

  3. NOTHING IS TRUSTED THAT CAN BE CHECKED.  The completion `(p,u,v)` of `p` to a basis of ℤ³
     and the site coordinates are search results, so the checker recomputes them and verifies
     `det (p,u,v) = ±1` rather than assuming it.  A wrong witness makes the checker return
     `false`; it can never make it return `true` wrongly.
-/

namespace Horizon

/-- An integer 3-vector. -/
structure V3 where
  x : Int
  y : Int
  z : Int
deriving Repr, DecidableEq

@[inline] def dot (a b : V3) : Int := a.x * b.x + a.y * b.y + a.z * b.z

/-- `det` of the matrix with rows `a`, `b`, `c`. -/
@[inline] def det3 (a b c : V3) : Int :=
  a.x * (b.y * c.z - b.z * c.y)
  - a.y * (b.x * c.z - b.z * c.x)
  + a.z * (b.x * c.y - b.y * c.x)

/-- A ball: centre `D⁻¹ • c` with `c` an integer vector, radius `rn / rd`. -/
structure Ball where
  c  : V3
  rn : Int
  rd : Int
deriving Repr

/-- The certificate for one direction: a quadtree over the unit cell of the projected lattice.
`leaf i j k` claims the current box lies inside ball `i` translated by `j·π_p u + k·π_p v`. -/
inductive Cert where
  | leaf (i : Nat) (j k : Int) : Cert
  | node (sw se nw ne : Cert) : Cert
deriving Repr

/-- Data for one direction: the vector `p`, a completion `u, v` to a basis of ℤ³, and the tree. -/
structure Dir where
  p : V3
  u : V3
  v : V3
  cert : Cert

/-- The integer Gram matrix `pp · G` of the basis `π_p u, π_p v` of `π_p ℤ³`. -/
@[inline] def gram (p u v : V3) : Int × Int × Int :=
  let pp := dot p p
  (dot u u * pp - dot u p * dot u p,
   dot u v * pp - dot u p * dot v p,
   dot v v * pp - dot v p * dot v p)

/-- `A x² + 2B x y + C y²`, i.e. `pp` times the squared length of `x·π_p u + y·π_p v`. -/
@[inline] def qform (g : Int × Int × Int) (x y : Int) : Int :=
  g.1 * x * x + 2 * g.2.1 * x * y + g.2.2 * y * y

/-- Coordinates of `π_p (D⁻¹ c)` in the basis `π_p u, π_p v`, scaled by `D`.

With `det (p,u,v) = s = ±1`, Cramer gives `c = α u + β v + γ p` with `α = s · det(c,v,p)`,
so `π_p c = α · π_p u + β · π_p v` and the coordinates of `D⁻¹ c` are `α/D, β/D`. -/
@[inline] def siteCoords (s : Int) (p u v : V3) (c : V3) : Int × Int :=
  (s * det3 c v p, s * det3 u c p)

/-- Euclidean remainder in `[0, D)`, used to bring a site into the unit cell. -/
@[inline] def modD (a D : Int) : Int := ((a % D) + D) % D

/-- Is the box `[x0,x1] × [y0,y1]`, in units of `1/den`, strictly inside the ball?

The ball has index `i`, is translated by `(j,k)` lattice steps, and its centre has coordinates
`(sx, sy)` in units of `1/D`.  Writing everything over the common denominator `den = D * 2^e`,
the four corners give four integer inequalities

    qform (corner - centre) * rd² < rn² * den² * pp,

which is exactly `|corner - centre|² < r²` cleared of denominators. -/
@[inline] def cornerOk (g : Int × Int × Int) (pp den rn rd : Int) (dx dy : Int) : Bool :=
  qform g dx dy * (rd * rd) < (rn * rn) * (den * den) * pp

/-- Check one leaf: all four corners of the box strictly inside the given translated ball. -/
def leafOk (g : Int × Int × Int) (pp D : Int) (b : Ball) (sx sy : Int)
    (x0 x1 y0 y1 : Int) (twoE : Int) (j k : Int) : Bool :=
  let den := D * twoE
  -- centre coordinates over `den`: (modD sx D + j*D) * twoE, likewise for y
  let cx := (modD sx D + j * D) * twoE
  let cy := (modD sy D + k * D) * twoE
  -- corner coordinates over `den`: x0 * D, etc. (the box is given in units of 1/2^e)
  let xa := x0 * D; let xb := x1 * D
  let ya := y0 * D; let yb := y1 * D
  cornerOk g pp den b.rn b.rd (xa - cx) (ya - cy)
  && cornerOk g pp den b.rn b.rd (xb - cx) (ya - cy)
  && cornerOk g pp den b.rn b.rd (xa - cx) (yb - cy)
  && cornerOk g pp den b.rn b.rd (xb - cx) (yb - cy)

/-- Walk the quadtree over the box `[x0,x1] × [y0,y1]` given in units of `1/2^e`. -/
def walk (g : Int × Int × Int) (pp D : Int) (balls : List Ball) (coords : List (Int × Int)) :
    Cert → Int → Int → Int → Int → Int → Nat → Bool
  | .leaf i j k, x0, x1, y0, y1, twoE, _ =>
      match balls[i]?, coords[i]? with
      | some b, some sc => leafOk g pp D b sc.1 sc.2 x0 x1 y0 y1 twoE j k
      | _, _ => false
  | .node sw se nw ne, x0, x1, y0, y1, twoE, fuel =>
      match fuel with
      | 0 => false
      | fuel + 1 =>
        -- double the resolution; the midpoint is exact in the finer units
        let X0 := 2 * x0; let X1 := 2 * x1; let Y0 := 2 * y0; let Y1 := 2 * y1
        let XM := x0 + x1; let YM := y0 + y1
        let e := 2 * twoE
        walk g pp D balls coords sw X0 XM Y0 YM e fuel
        && walk g pp D balls coords se XM X1 Y0 YM e fuel
        && walk g pp D balls coords nw X0 XM YM Y1 e fuel
        && walk g pp D balls coords ne XM X1 YM Y1 e fuel

/-- Check the certificate for one direction.

Returns `true` only if: `(p,u,v)` really is a basis of `ℤ³` (`det = ±1`), and every leaf of the
quadtree over the unit cell is strictly inside the ball it names. -/
def checkDir (D : Int) (balls : List Ball) (d : Dir) : Bool :=
  let s := det3 d.p d.u d.v
  if s != 1 && s != -1 then false
  else
    let g := gram d.p d.u d.v
    let pp := dot d.p d.p
    let coords := balls.map (fun b => siteCoords s d.p d.u d.v b.c)
    walk g pp D balls coords d.cert 0 1 0 1 1 64

/-- Check every direction. -/
def checkAll (D : Int) (balls : List Ball) (ds : List Dir) : Bool :=
  ds.all (checkDir D balls)

end Horizon
