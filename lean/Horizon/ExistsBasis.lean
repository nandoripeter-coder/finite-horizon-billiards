/-
  Non-vacuity: a lattice basis with a prescribed positive-definite Gram matrix EXISTS (Cholesky, with real square
  roots).  The general-lattice theorems quantify over all `L : LatBasis G sG`; this file shows that such an `L`
  exists whenever the leading principal minors of `Gi` are positive.
-/
import Horizon.GramG

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- **Cholesky.**  If `sG > 0`, `a₁₁ > 0`, `a₁₁a₂₂ − a₁₂² > 0` and `det Gi > 0`, there are vectors
`b₁, b₂, b₃ ∈ ℝ³` with Gram matrix `Gi / sG`. -/
theorem exists_latBasis (G : Sym3) (sG : Int) (hs : 0 < sG) (h1 : 0 < G.a11)
    (h2 : 0 < G.a11 * G.a22 - G.a12 * G.a12)
    (h3 : 0 < G.a11 * (G.a22 * G.a33 - G.a23 * G.a23) - G.a12 * (G.a12 * G.a33 - G.a23 * G.a13)
            + G.a13 * (G.a12 * G.a23 - G.a22 * G.a13)) :
    Nonempty (LatBasis G sG) := by
  have hs0 : (0 : ℝ) < (sG : ℝ) := by exact_mod_cast hs
  have hA : (0 : ℝ) < (G.a11 : ℝ) := by exact_mod_cast h1
  have hP : (0 : ℝ) < (G.a11 : ℝ) * G.a22 - G.a12 * G.a12 := by exact_mod_cast h2
  have hDt : (0 : ℝ) < (G.a11 : ℝ) * (G.a22 * G.a33 - G.a23 * G.a23) - G.a12 * (G.a12 * G.a33 - G.a23 * G.a13)
      + G.a13 * (G.a12 * G.a23 - G.a22 * G.a13) := by exact_mod_cast h3
  obtain ⟨r1, hr1p, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r * r = (G.a11 : ℝ) / sG :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr (by positivity), Real.mul_self_sqrt (by positivity)⟩
  obtain ⟨r2, hr2p, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r * r = ((G.a11 : ℝ) * G.a22 - G.a12 * G.a12) / ((G.a11 : ℝ) * sG) :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr (by positivity), Real.mul_self_sqrt (by positivity)⟩
  obtain ⟨r3, -, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r * r =
      ((G.a11 : ℝ) * (G.a22 * G.a33 - G.a23 * G.a23) - G.a12 * (G.a12 * G.a33 - G.a23 * G.a13)
        + G.a13 * (G.a12 * G.a23 - G.a22 * G.a13)) / ((sG : ℝ) * ((G.a11 : ℝ) * G.a22 - G.a12 * G.a12)) :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr (by positivity), Real.mul_self_sqrt (by positivity)⟩
  -- e = g23 − g12 g13 / g11, and the third basis vector uses e·r2/d2 = e/r2
  set P : ℝ := (G.a11 : ℝ) * G.a22 - G.a12 * G.a12 with hPdef
  set ee : ℝ := ((G.a11 : ℝ) * G.a23 - G.a12 * G.a13) / ((G.a11 : ℝ) * sG) with hee
  let b1 : E := WithLp.toLp 2 ![r1, 0, 0]
  let b2 : E := WithLp.toLp 2 ![(G.a12 : ℝ) * r1 / G.a11, r2, 0]
  let b3 : E := WithLp.toLp 2 ![(G.a13 : ℝ) * r1 / G.a11, ee * r2 * ((G.a11 : ℝ) * sG) / P, r3]
  have ip : ∀ x y : E, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hA0 : (G.a11 : ℝ) ≠ 0 := hA.ne'
  have hs00 : (sG : ℝ) ≠ 0 := hs0.ne'
  have hP0 : P ≠ 0 := hP.ne'
  have hP1 : (G.a11 : ℝ) * G.a22 - (G.a12 : ℝ) ^ 2 ≠ 0 := by rw [sq]; exact hP.ne'
  have hP2 : -(G.a12 : ℝ) ^ 2 + G.a11 * G.a22 ≠ 0 := by rw [sq]; linarith [hP]
  refine ⟨⟨b1, b2, b3, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [ip]; simp [b1]; linear_combination hr1
  · rw [ip]; simp [b1, b2]
    linear_combination (norm := skip) ((G.a12 : ℝ) / G.a11) * hr1
    field_simp; ring
  · rw [ip]; simp [b1, b3]
    linear_combination (norm := skip) ((G.a13 : ℝ) / G.a11) * hr1
    field_simp; ring
  · rw [ip]; simp [b2]
    linear_combination (norm := skip) ((G.a12 : ℝ) ^ 2 / (G.a11 : ℝ) ^ 2) * hr1 + hr2
    field_simp; ring
  · rw [ip]; simp [b2, b3]
    linear_combination (norm := skip) ((G.a12 : ℝ) * G.a13 / (G.a11 : ℝ) ^ 2) * hr1
      + (ee * ((G.a11 : ℝ) * sG) / P) * hr2
    simp only [hee, hPdef]
    field_simp; ring
  · rw [ip]; simp [b3]
    linear_combination (norm := skip) ((G.a13 : ℝ) ^ 2 / (G.a11 : ℝ) ^ 2) * hr1
      + (ee ^ 2 * ((G.a11 : ℝ) * sG) ^ 2 / P ^ 2) * hr2 + hr3
    simp only [hee, hPdef]
    field_simp; ring

end
end Horizon
