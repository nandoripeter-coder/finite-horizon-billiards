/-
  Layer 3, first piece: lines.

  Everything so far has been about coordinates in a projected plane.  This file introduces the
  object the theorem is actually about -- a line in R^3 -- and proves the equivalence on which the
  whole reduction rests:

      the line through q with direction v meets the ball B(z,r)
        <-> the projection of q - z along v is shorter than r.

  This is the projection criterion, for a single direction.  It needs no lattice theory
  and none of the prerequisites Mathlib is missing, and it is what turns `checkDir_sound` from a
  statement about coordinates into a statement about lines.

  The minimiser is exact and explicit: `projP v (q - z)` is *itself* the displacement at the
  closest point of the line, so the forward direction is a computation rather than an infimum
  argument, and no compactness or completeness is used.
-/

import Horizon.Gram
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {v w x : E}

/-- `projP v` annihilates `v`. -/
@[simp] lemma projP_self (hv : ⟪v, v⟫ ≠ 0) : projP v v = 0 := by
  rw [projP, div_self hv, one_smul, sub_self]

lemma projP_add (v x y : E) : projP v (x + y) = projP v x + projP v y := by
  simp only [projP, inner_add_left, add_div, add_smul]
  abel

lemma projP_sub (v x y : E) : projP v (x - y) = projP v x - projP v y := by
  simp only [projP, inner_sub_left, sub_div, sub_smul]
  abel

lemma projP_smul (v : E) (t : ℝ) (x : E) : projP v (t • x) = t • projP v x := by
  simp only [projP, real_inner_smul_left, smul_sub, smul_smul]
  ring_nf

/-- Adding a multiple of `v` does not change the projection along `v`. -/
lemma projP_add_smul (hv : ⟪v, v⟫ ≠ 0) (x : E) (t : ℝ) :
    projP v (x + t • v) = projP v x := by
  rw [projP_add, projP_smul, projP_self hv, smul_zero, add_zero]

/-- The projection does not increase the norm. -/
lemma norm_projP_le (hv : ⟪v, v⟫ ≠ 0) (x : E) : ‖projP v x‖ ≤ ‖x‖ := by
  have h := inner_projP v x x hv
  have hx : ⟪projP v x, projP v x⟫ = ⟪x, x⟫ - ⟪x, v⟫ * ⟪x, v⟫ / ⟪v, v⟫ := h
  have hvpos : 0 < ⟪v, v⟫ := lt_of_le_of_ne (real_inner_self_nonneg) (Ne.symm hv)
  have : ‖projP v x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hx]
    have : 0 ≤ ⟪x, v⟫ * ⟪x, v⟫ / ⟪v, v⟫ :=
      div_nonneg (mul_self_nonneg _) real_inner_self_nonneg
    linarith
  nlinarith [norm_nonneg (projP v x), norm_nonneg x, this]

/-- **A line meets a ball iff the projected point is in the projected disk.**

The line is `{q + t • v : t ∈ ℝ}` and the ball is `B(z, r)`; `v ≠ 0` is expressed as
`⟪v,v⟫ ≠ 0`. -/
theorem line_meets_ball_iff (hv : ⟪v, v⟫ ≠ 0) (q z : E) (r : ℝ) :
    (∃ t : ℝ, dist (q + t • v) z < r) ↔ ‖projP v (q - z)‖ < r := by
  constructor
  · rintro ⟨t, ht⟩
    have hrw : q + t • v - z = (q - z) + t • v := by abel
    have : ‖projP v (q - z)‖ ≤ ‖q + t • v - z‖ := by
      rw [hrw, ← projP_add_smul hv (q - z) t]
      exact norm_projP_le hv _
    calc ‖projP v (q - z)‖ ≤ ‖q + t • v - z‖ := this
      _ = dist (q + t • v) z := (dist_eq_norm _ _).symm
      _ < r := ht
  · intro h
    -- the exact minimiser: at this `t` the displacement IS the projection
    refine ⟨-(⟪q - z, v⟫ / ⟪v, v⟫), ?_⟩
    have : q + (-(⟪q - z, v⟫ / ⟪v, v⟫)) • v - z = projP v (q - z) := by
      simp only [projP, neg_smul]
      abel
    rw [dist_eq_norm, this]
    exact h

/-- A line is *free* when it meets no ball of the family.  `S` is a set of (centre, radius)
pairs; taking a `Set` rather than a `List` is what lets the family be infinite, which the
`ℤ³`-periodic configuration is. -/
def FreeLine (S : Set (E × ℝ)) (q v : E) : Prop :=
  ∀ b ∈ S, ∀ t : ℝ, ¬ dist (q + t • v) b.1 < b.2

/-- **The criterion, for one direction.**  There is no free line of direction `v` if and only if
the projected balls cover: every point of the plane is within `r` of some projected centre. -/
theorem no_free_line_iff (hv : ⟪v, v⟫ ≠ 0) (S : Set (E × ℝ)) :
    (∀ q, ¬ FreeLine S q v) ↔ ∀ q : E, ∃ b ∈ S, ‖projP v (q - b.1)‖ < b.2 := by
  constructor
  · intro h q
    by_contra hc
    push_neg at hc
    exact h q (fun b hb t hlt =>
      absurd ((line_meets_ball_iff hv q b.1 b.2).1 ⟨t, hlt⟩) (not_lt.2 (hc b hb)))
  · intro h q hfree
    obtain ⟨b, hb, hlt⟩ := h q
    obtain ⟨t, ht⟩ := (line_meets_ball_iff hv q b.1 b.2).2 hlt
    exact hfree b hb t ht

end

end Horizon
