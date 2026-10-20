/-
  Layer 3: from coordinates to geometry.

  `checkDir_sound` says the projected balls cover, in the coordinates `pt p u v x y =
  x·π_p u + y·π_p v`.  To turn that into a statement about lines we need every point of the
  projected plane to HAVE such coordinates, i.e. that `π_p u, π_p v` span `p^⊥`.

  That is where `det (p,u,v) = ±1` -- verified by the checker since layer 1 and unused until now --
  finally earns its place.  Only `det ≠ 0` is needed for the span: `(p,u,v)` is then a basis of
  `ℝ³`, and applying `π_p` to a decomposition kills the `p` term.  The decomposition itself is
  Cramer's rule, which for `3 × 3` is a polynomial identity and so is proved componentwise by
  `ring` rather than by any linear-algebra API.

  (Unimodularity -- `det = ±1` rather than merely `≠ 0` -- is what makes `π_p u, π_p v` generate
  the projected *lattice*, which is a separate statement not needed here: the translates produced
  by `checkDir_sound` are already of the form `j·π_p u + k·π_p v`, and that is manifestly `π_p` of
  the integer vector `j u + k v`.)
-/

import Horizon.Line
import Horizon.Cover

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- `pt` with all three vectors in `E` rather than integral.  Definitionally `pt` on `toE`. -/
def pt' (p u v : E) (a b : ℝ) : E := a • projP p u + b • projP p v

@[simp] lemma pt'_toE (p u v : V3) (a b : ℝ) : pt' p.toE u.toE v.toE a b = pt p u v a b := rfl

/-- Determinant of the matrix with rows `a, b, c`, for points of `E`. -/
def dete (a b c : E) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1)
  - a 1 * (b 0 * c 2 - b 2 * c 0)
  + a 2 * (b 0 * c 1 - b 1 * c 0)

@[simp] lemma dete_toE (a b c : V3) : dete a.toE b.toE c.toE = ((det3 a b c : Int) : ℝ) := by
  simp [dete, det3, V3.toE]
  try push_cast
  try ring

/-- Cramer's rule with the denominator cleared: a polynomial identity in the twelve
coordinates, so `ring` proves it once the component is fixed. -/
lemma cramer_cleared (p u v z : E) (i : Fin 3) :
    dete p u v * z i = dete z u v * p i + dete p z v * u i + dete p u z * v i := by
  fin_cases i <;> simp [dete] <;> ring

/-- **Cramer.**  If `det (p,u,v) ≠ 0` then every point of `E` decomposes in the basis `p, u, v`. -/
lemma cramer {p u v : E} (hd : dete p u v ≠ 0) (z : E) :
    z = (dete z u v / dete p u v) • p + (dete p z v / dete p u v) • u
        + (dete p u z / dete p u v) • v := by
  ext i
  have h := cramer_cleared p u v z i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h

/-- **The span statement.**  Every point of `E` has its `π_p`-projection in the span of
`π_p u, π_p v`, with explicit coordinates. -/
theorem projP_mem_span {p u v : E} (hd : dete p u v ≠ 0) (hp : ⟪p, p⟫ ≠ 0) (z : E) :
    projP p z = pt' p u v (dete p z v / dete p u v) (dete p u z / dete p u v) := by
  conv_lhs => rw [cramer hd z]
  rw [projP_add, projP_add, projP_smul, projP_smul, projP_smul, projP_self hp, smul_zero,
    zero_add]
  rfl

end

end Horizon
