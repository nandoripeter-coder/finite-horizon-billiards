/-
  d = 4: three independent integer normals make a direction rational.

  For integer vectors `m₁, m₂, m₃` the 4-D cross product `cross m₁ m₂ m₃` (the signed 3 × 3 minors)
  satisfies `⟪cross, y⟫ = det(y; m₁; m₂; m₃)`.  It is an integer vector orthogonal to every `mᵢ`, and
  nonzero when the `mᵢ` are independent (some standard basis vector completes them to a basis, and
  a basis has nonzero determinant -- `Matrix.linearIndependent_rows_iff_isUnit`).  So a nonzero `v`
  orthogonal to three independent integer vectors is a real multiple of an integer vector.
-/

import Horizon.D4.Hyper

namespace Horizon.D4

noncomputable section
open Kronecker Submodule Module
open scoped RealInnerProductSpace

/-- The 4-D cross product of three integer vectors (cofactors of the first row). -/
def cross (m1 m2 m3 : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![ (m1 1 * (m2 2 * m3 3 - m2 3 * m3 2) - m1 2 * (m2 1 * m3 3 - m2 3 * m3 1) + m1 3 * (m2 1 * m3 2 - m2 2 * m3 1)),
    -(m1 0 * (m2 2 * m3 3 - m2 3 * m3 2) - m1 2 * (m2 0 * m3 3 - m2 3 * m3 0) + m1 3 * (m2 0 * m3 2 - m2 2 * m3 0)),
     (m1 0 * (m2 1 * m3 3 - m2 3 * m3 1) - m1 1 * (m2 0 * m3 3 - m2 3 * m3 0) + m1 3 * (m2 0 * m3 1 - m2 1 * m3 0)),
    -(m1 0 * (m2 1 * m3 2 - m2 2 * m3 1) - m1 1 * (m2 0 * m3 2 - m2 2 * m3 0) + m1 2 * (m2 0 * m3 1 - m2 1 * m3 0)) ]

/-- The determinant with rows `y, m₁, m₂, m₃`, as a `Matrix`. -/
def rowMat (y : E) (m1 m2 m3 : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![(fun j => y j), (fun j => (m1 j : ℝ)), (fun j => (m2 j : ℝ)), (fun j => (m3 j : ℝ))]

lemma inner_cross (m1 m2 m3 : Fin 4 → ℤ) (y : E) :
    ⟪zvec (cross m1 m2 m3), y⟫ = (rowMat y m1 m2 m3).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [rowMat, cross, PiLp.inner_apply, Fin.sum_univ_four, Matrix.det_fin_three,
    Fin.succAbove, Matrix.submatrix]
  ring

lemma inner_cross_self (m1 m2 m3 : Fin 4 → ℤ) :
    ⟪zvec (cross m1 m2 m3), zvec m1⟫ = 0 ∧ ⟪zvec (cross m1 m2 m3), zvec m2⟫ = 0 ∧
      ⟪zvec (cross m1 m2 m3), zvec m3⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [cross, PiLp.inner_apply, Fin.sum_univ_four]; ring

/-- Independent rows have nonzero determinant. -/
lemma det_ne_zero_of_indep {A : Matrix (Fin 4) (Fin 4) ℝ} (h : LinearIndependent ℝ A.row) :
    A.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det A).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

/-- **Three independent integer normals ⇒ a nonzero integer vector orthogonal to all of them.** -/
lemma cross_ne_zero {m1 m2 m3 : Fin 4 → ℤ}
    (hind : LinearIndependent ℝ ![zvec m1, zvec m2, zvec m3]) : zvec (cross m1 m2 m3) ≠ 0 := by
  intro h0
  have hdet : ∀ y : E, (rowMat y m1 m2 m3).det = 0 := fun y => by
    rw [← inner_cross, h0, inner_zero_left]
  -- some standard basis vector is outside the span of the three
  set S := Submodule.span ℝ (Set.range ![zvec m1, zvec m2, zvec m3])
  have hS : Module.finrank ℝ S = 3 := by
    rw [finrank_span_eq_card hind]; simp
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, EuclideanSpace.single j (1 : ℝ) ∉ S := by
    by_contra hall
    push Not at hall
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq, Submodule.span_le]
      rintro x ⟨k, rfl⟩
      simpa using hall k
    have : Module.finrank ℝ S = 4 := by rw [htop, finrank_top]; simp
    omega
  -- then the four rows are independent
  have hind4 : LinearIndependent ℝ ![EuclideanSpace.single j (1 : ℝ), zvec m1, zvec m2, zvec m3] :=
    linearIndependent_finCons.2 ⟨hind, hj⟩
  refine det_ne_zero_of_indep ?_ (hdet (EuclideanSpace.single j 1))
  have e : (rowMat (EuclideanSpace.single j 1) m1 m2 m3).row =
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) ∘ ![EuclideanSpace.single j (1 : ℝ), zvec m1, zvec m2, zvec m3] := by
    funext i k
    fin_cases i <;> rfl
  rw [e]
  exact hind4.map' _ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).ker

/-- **A direction orthogonal to three independent integer vectors is rational.** -/
theorem rational_of_three {v : E} (hv : v ≠ 0) {m1 m2 m3 : Fin 4 → ℤ}
    (hind : LinearIndependent ℝ ![zvec m1, zvec m2, zvec m3])
    (h1 : ⟪zvec m1, v⟫ = 0) (h2 : ⟪zvec m2, v⟫ = 0) (h3 : ⟪zvec m3, v⟫ = 0) :
    ∃ c : ℝ, v = c • zvec (cross m1 m2 m3) := by
  set S := Submodule.span ℝ (Set.range ![zvec m1, zvec m2, zvec m3])
  have hS : Module.finrank ℝ S = 3 := by rw [finrank_span_eq_card hind]; simp
  have hSperp : Module.finrank ℝ Sᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal S
    have h4 : Module.finrank ℝ E = 4 := by simp
    omega
  have hperp : ∀ w : E, (⟪zvec m1, w⟫ = 0 ∧ ⟪zvec m2, w⟫ = 0 ∧ ⟪zvec m3, w⟫ = 0) → w ∈ Sᗮ := by
    rintro w ⟨a1, a2, a3⟩
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro x ⟨i, rfl⟩
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons] <;>
        first | exact a1 | exact a2 | exact a3 |
          (rw [real_inner_comm]; first | exact a1 | exact a2 | exact a3)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx; rw [real_inner_smul_right, hx, mul_zero]
  have hc := cross_ne_zero hind
  obtain ⟨c1, c2, c3⟩ := inner_cross_self m1 m2 m3
  have hcS : zvec (cross m1 m2 m3) ∈ Sᗮ :=
    hperp _ ⟨by rwa [real_inner_comm], by rwa [real_inner_comm], by rwa [real_inner_comm]⟩
  have hvS : v ∈ Sᗮ := hperp v ⟨h1, h2, h3⟩
  -- a one-dimensional space is spanned by any nonzero element
  have hspan : Sᗮ = Submodule.span ℝ {zvec (cross m1 m2 m3)} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]; exact hcS
    · rw [hSperp, finrank_span_singleton hc]
  rw [hspan] at hvS
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 hvS
  exact ⟨c, hc'.symm⟩

end

end Horizon.D4
