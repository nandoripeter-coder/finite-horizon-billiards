/-
  The λ₁ dichotomy over `ℤ³`: either Theorem A′ closes the direction, or it has a short normal.

  For a primitive `p`, Bezout gives a completion with determinant exactly `1` (no parity fix —
  that was an FCC artefact), and `ReducedZ3.exists_reducedZ` picks the valid pair with the least
  `A = qv p u`.  That least `A` IS `λ₁(ℤ³ ∩ p^⊥)²`: `qv p u = |u × p|²` and `u × p` runs over the
  whole lattice as `u` runs over `ℤ³`, since `p × ℤ³` and `ℤ³ ∩ p^⊥` have the same covolume `|p|`.

  So one of two things holds:

    * `A ≥ 102`, i.e. `λ₁ > C_T/r = 10.06`: `KeyZ3.key_inequality_Z3` with Hermite's `3A² ≤ 4pp`
      gives `A/pp + 1/A < 4r²`, which through `gram_bridge` and `norm_sq_gs_eq` is exactly the
      Babai quantity `ShortZ3.line_meets_of_short_Z3` consumes;
    * `A ≤ 101`: then `n = u × p` is a nonzero integer vector orthogonal to `p` with
      `|n|² = A ≤ 101`, which is what the Lemma-G branch needs.

  Nothing here decides WHICH; that is the point — the dichotomy is exhaustive.
-/
import Horizon.ReducedZ3
import Horizon.LemmaGMeet

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- A valid pair over `ℤ³`: Bezout, and no parity condition to repair. -/
theorem exists_validZ {p : V3} (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) :
    ∃ u v, ValidZ p 1 u v := by
  obtain ⟨u, v, hdet⟩ := exists_completion hprim
  exact ⟨u, v, Or.inl hdet⟩

/-- **The dichotomy.** -/
theorem babai_or_short_normal {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩)
    (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) :
    (∃ u v : V3, det3 p u v ≠ 0 ∧
        ‖projP p.toE u.toE‖ ^ 2 + ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
          < 4 * ((759 : ℝ) / 10000) ^ 2)
      ∨ (∃ n : V3, n ≠ ⟨0, 0, 0⟩ ∧ dot p n = 0 ∧ dot n n ≤ 101) := by
  obtain ⟨u, v, hval, hA0, hherm⟩ := exists_reducedZ (p := p) (e := 1) one_ne_zero
    (exists_validZ hprim)
  have hpp : 0 < dot p p := dot_pos_of_ne hp0
  by_cases hA : 102 ≤ qv p u
  · left
    have hdd : det3 p u v * det3 p u v = 1 := by
      rcases hval with h | h <;> (rw [h]; try ring)
    have hdne : det3 p u v ≠ 0 := by
      intro h; rw [h] at hdd; simp at hdd
    have hherm' : 3 * (qv p u * qv p u) ≤ 4 * dot p p := by
      have := hherm; simpa using this
    have hineq := key_inequality_Z3 hA hpp hherm'
    refine ⟨u, v, hdne, ?_⟩
    -- the bridge: the Babai quantity is `A/pp + d²/A`
    have hppne : dot p p ≠ 0 := ne_of_gt hpp
    have hppR : (0 : ℝ) < ((dot p p : ℤ) : ℝ) := by exact_mod_cast hpp
    have hAR : (0 : ℝ) < ((qv p u : ℤ) : ℝ) := by exact_mod_cast hA0
    have hX : ‖projP p.toE u.toE‖ ^ 2 = ((qv p u : ℤ) : ℝ) / ((dot p p : ℤ) : ℝ) := by
      have h := gram_bridge p u v hppne 1 0
      simp only [one_smul, zero_smul, add_zero] at h
      rw [eq_div_iff hppR.ne', mul_comm, qv_eq_gram p u v]
      simpa using h
    have hprod := norm_sq_gs_eq p u v hpp hdne
    have hY : ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
        = ((det3 p u v : ℤ) : ℝ) ^ 2 / ((qv p u : ℤ) : ℝ) := by
      rw [hX] at hprod
      rw [eq_div_iff hAR.ne']
      field_simp at hprod
      linarith
    have hd1 : ((det3 p u v : ℤ) : ℝ) ^ 2 = 1 := by
      have : ((det3 p u v * det3 p u v : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by rw [hdd]
      push_cast at this
      nlinarith [this]
    rw [hX, hY, hd1]
    have key : 25000000 * (((qv p u : ℤ) : ℝ) * ((qv p u : ℤ) : ℝ) + ((dot p p : ℤ) : ℝ))
        < 576081 * (((qv p u : ℤ) : ℝ) * ((dot p p : ℤ) : ℝ)) := by exact_mod_cast hineq
    rw [div_add_div _ _ hppR.ne' hAR.ne', div_lt_iff₀ (by positivity)]
    nlinarith [key, hppR, hAR]
  · right
    refine ⟨cross u p, ?_, ?_, ?_⟩
    · intro h
      have hz : qv p u = 0 := by rw [qv_eq_cross, h]; simp [dot]
      omega
    · have h0 : det3 u p p = 0 := by simp only [det3]; ring
      have hdc := dot_cross_eq_det3 u p p
      rw [h0] at hdc
      rw [dot_comm]
      exact hdc
    · rw [← qv_eq_cross]; omega

end

end Horizon
