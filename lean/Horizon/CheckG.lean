/-
  Layer 1 for a GENERAL lattice torus `ℝ³/Λ`, `Λ = B ℤ³`, given only through its Gram matrix
  `G = Gi / sG` (`Gi` an integer symmetric matrix, `sG > 0`).  Coordinates are lattice coordinates;
  the projected plane is `p^⊥` in the `G` inner product.

  Everything in `Check.lean` is reused verbatim: the quadtree walk only ever compares
  `qform g dx dy * rd²` with `rn² * den² * pp`.  With the `G` products taken as `dotG = aᵀ Gi b`
  (i.e. `sG` times the true ones), the true plane Gram is `gramG / sG²` and the true `pp` is
  `ppG / sG`, so the true test `qform_true / pp_true < r²` is

      qform gramG dx dy * rd² < rn² * den² * (ppG * sG),

  i.e. `walk` called with `pp := ppG * sG`.  The site coordinates (Cramer with `(p,u,v)`) do not
  depend on the metric, and `det (p,u,v) = ±1` is still checked rather than assumed.
-/
import Horizon.Check

namespace Horizon

/-- A symmetric integer 3×3 matrix, by its six entries. -/
structure Sym3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a22 : Int
  a23 : Int
  a33 : Int
deriving Repr

/-- `aᵀ Gi b`. -/
@[inline] def dotG (G : Sym3) (a b : V3) : Int :=
  a.x * (G.a11 * b.x + G.a12 * b.y + G.a13 * b.z)
  + a.y * (G.a12 * b.x + G.a22 * b.y + G.a23 * b.z)
  + a.z * (G.a13 * b.x + G.a23 * b.y + G.a33 * b.z)

/-- `ppG · (plane Gram)` of the basis `π_p u, π_p v`, all products in `Gi` (`sG²` times the true one). -/
@[inline] def gramG (G : Sym3) (p u v : V3) : Int × Int × Int :=
  let pp := dotG G p p
  (dotG G u u * pp - dotG G u p * dotG G u p,
   dotG G u v * pp - dotG G u p * dotG G v p,
   dotG G v v * pp - dotG G v p * dotG G v p)

/-- Check the certificate for one direction in the `G` metric. -/
def checkDirG (G : Sym3) (sG D : Int) (balls : List Ball) (d : Dir) : Bool :=
  let s := det3 d.p d.u d.v
  if s != 1 && s != -1 then false
  else if sG ≤ 0 then false
  else
    let g := gramG G d.p d.u d.v
    let pp := dotG G d.p d.p * sG
    let coords := balls.map (fun b => siteCoords s d.p d.u d.v b.c)
    walk g pp D balls coords d.cert 0 1 0 1 1 64

def checkAllG (G : Sym3) (sG D : Int) (balls : List Ball) (ds : List Dir) : Bool :=
  ds.all (checkDirG G sG D balls)

/-- Sanity: with `G = I`, `sG = 1` this is `checkDir` exactly (`pp * 1`). -/
theorem checkDirG_id (D : Int) (balls : List Ball) (d : Dir) :
    checkDirG ⟨1, 0, 0, 1, 0, 1⟩ 1 D balls d = checkDir D balls d := by
  unfold checkDirG checkDir
  have hdot : ∀ a b : V3, dotG ⟨1, 0, 0, 1, 0, 1⟩ a b = dot a b := by
    intro a b; unfold dotG dot
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  have hgram : gramG ⟨1, 0, 0, 1, 0, 1⟩ d.p d.u d.v = gram d.p d.u d.v := by
    unfold gramG gram; simp only [hdot]
  have h1 : ¬ ((1 : Int) ≤ 0) := by decide
  simp only [hgram, hdot, Int.mul_one, h1, if_false]

end Horizon
