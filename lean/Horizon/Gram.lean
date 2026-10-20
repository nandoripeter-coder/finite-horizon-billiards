/-
  Layer 2, part 2: the Gram bridge.

  This is the lemma that joins layer 1's integer arithmetic to real geometry.  The checker works
  in the basis `π_p u, π_p v` of the projected lattice and never takes a square root; it compares
  `qform g dx dy` against `rn² den² pp`.  For that to mean anything about distances we need

      ⟪p,p⟫ · ‖x·π_p u + y·π_p v‖²  =  A x² + 2B xy + C y²        (`gram_bridge`)

  with `(A,B,C) = gram p u v` the *integer* matrix of `Check.lean`.  Multiplying by `⟪p,p⟫` is
  what clears the denominator: the projection `π_p w = w - (⟪w,p⟫/⟪p,p⟫) p` has rational
  coefficients, so `⟪π_p u, π_p v⟫ = ⟪u,v⟫ - ⟪u,p⟫⟪v,p⟫/⟪p,p⟫`, and `⟪p,p⟫` times that is an
  integer.  No orthonormal frame of `p^⊥` is ever constructed, which is the whole point: building
  one needs a square root and would put irrational coordinates into the certificate.
-/

import Horizon.Check
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- Ambient space.  `EuclideanSpace` gives the inner product, the norm and, later, convex balls. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An integer vector as a point of `E`. -/
def V3.toE (v : V3) : E := WithLp.toLp 2 ![(v.x : ℝ), (v.y : ℝ), (v.z : ℝ)]

@[simp] lemma inner_toE (a b : V3) : ⟪a.toE, b.toE⟫ = ((dot a b : Int) : ℝ) := by
  simp [V3.toE, dot, PiLp.inner_apply, Fin.sum_univ_three]
  push_cast
  ring

lemma dot_comm (a b : V3) : dot a b = dot b a := by simp only [dot]; ring

/-- Orthogonal projection along `p`, written out.  Rational in the coordinates of `p` and `w`. -/
def projP (p w : E) : E := w - (⟪w, p⟫ / ⟪p, p⟫) • p

lemma inner_projP (p a b : E) (hp : ⟪p, p⟫ ≠ 0) :
    ⟪projP p a, projP p b⟫ = ⟪a, b⟫ - ⟪a, p⟫ * ⟪b, p⟫ / ⟪p, p⟫ := by
  simp only [projP, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p a, real_inner_comm p b]
  field_simp
  ring

/-- **The Gram bridge.**  `⟪p,p⟫` times a real squared length equals the integer quadratic form
that the checker evaluates. -/
theorem gram_bridge (p u v : V3) (hp : dot p p ≠ 0) (x y : ℝ) :
    ((dot p p : Int) : ℝ) * ‖x • projP p.toE u.toE + y • projP p.toE v.toE‖ ^ 2
      = ((gram p u v).1 : ℝ) * x ^ 2
        + 2 * ((gram p u v).2.1 : ℝ) * x * y
        + ((gram p u v).2.2 : ℝ) * y ^ 2 := by
  have hp' : ⟪p.toE, p.toE⟫ ≠ 0 := by
    rw [inner_toE]; exact_mod_cast hp
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_projP _ _ _ hp', gram, inner_toE, real_inner_comm v.toE u.toE]
  field_simp
  push_cast
  rw [dot_comm v u]
  ring

end

end Horizon
