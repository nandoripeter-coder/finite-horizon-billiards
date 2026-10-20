/-
  From `u × v = ±n` to spanning: the step `Bases.lean` left open.

  `Bases.lean` checks that the emitted `(u,v)` lies in `n^⊥`, is Gauss-reduced, and satisfies
  `u × v = ±n`, and records that the last is the exact condition for `(u,v)` to generate the whole
  lattice `ℤ³ ∩ n^⊥` rather than a proper sublattice.  It does not prove that it generates it.

  This file does.  The route is Cramer plus the divisibility `LemmaG.nn_dvd_det`:

      det(u,v,n)·x = det(x,v,n)·u + det(u,x,n)·v + det(u,v,x)·n     (a `ring` identity)

  where, for `x ⊥ n`, the last term vanishes and the first two determinants are multiples of
  `⟪n,n⟫` -- which is exactly `nn_dvd_det`, the one genuinely new lemma of Lemma G.  Since
  `det(u,v,n) = ⟪u × v, n⟫ = ±⟪n,n⟫`, dividing by `⟪n,n⟫` leaves integer coefficients.

  So the divisibility that gives Lemma G its spacing is the same fact that makes the
  enumeration exhaustive.
-/
import Horizon.LemmaGMeet
import Horizon.CompleteEnum
import Horizon.Complete

namespace Horizon

theorem crossI_eq (a b : V3) : crossI a b = crossP a b := rfl

/-- `det(u,v,n) = ⟪u × v, n⟫`. -/
theorem det3_eq_dot_crossI (u v n : V3) : det3 u v n = dot (crossI u v) n := by
  simp only [det3, crossI, dot]; ring

/-- **Cramer over `ℤ³`**, componentwise. -/
theorem cramer3 (x u v n : V3) :
    (det3 u v n * x.x = det3 x v n * u.x + det3 u x n * v.x + det3 u v x * n.x)
    ∧ (det3 u v n * x.y = det3 x v n * u.y + det3 u x n * v.y + det3 u v x * n.y)
    ∧ (det3 u v n * x.z = det3 x v n * u.z + det3 u x n * v.z + det3 u v x * n.z) := by
  simp only [det3]
  refine ⟨by ring, by ring, by ring⟩

/-- **Spanning.**  For primitive `n`, a reduced pair with `u × v = ±n` generates `ℤ³ ∩ n^⊥`. -/
theorem exists_combo {n u v x : V3}
    (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (hu : dot u n = 0) (hv : dot v n = 0) (hx : dot x n = 0)
    (hcross : crossI u v = n ∨ crossI u v = ⟨-n.x, -n.y, -n.z⟩) :
    ∃ a b : Int, x = combo u v a b := by
  have hnn : 0 < dot n n := dot_pos_of_ne (ne_zero_of_prim hprim)
  have hnn0 : dot n n ≠ 0 := ne_of_gt hnn
  -- the two divisibilities, from `nn_dvd_det`
  obtain ⟨a₀, ha₀⟩ : dot n n ∣ det3 x v n := nn_dvd_det hprim hx hv
  obtain ⟨b₀, hb₀⟩ : dot n n ∣ det3 u x n := by
    have h := nn_dvd_det hprim hx hu
    have he : det3 u x n = -det3 x u n := by simp only [det3]; ring
    rw [he]
    exact Dvd.dvd.neg_right h
  -- the third determinant vanishes
  have h3 : det3 u v x = 0 := by
    have he : det3 u v x = dot x (crossI u v) := by simp only [det3, crossI, dot]; ring
    rw [he]
    rcases hcross with h | h <;> rw [h]
    · exact hx
    · simp only [dot] at hx ⊢; linarith
  have hcr := cramer3 x u v n
  rcases hcross with h | h
  · have hd : det3 u v n = dot n n := by rw [det3_eq_dot_crossI, h]
    refine ⟨a₀, b₀, ?_⟩
    obtain ⟨x1, x2, x3⟩ := x
    simp only [combo, V3.mk.injEq]
    rw [hd, ha₀, hb₀, h3] at hcr
    refine ⟨?_, ?_, ?_⟩ <;>
      [ (have := hcr.1); (have := hcr.2.1); (have := hcr.2.2) ] <;>
      · apply mul_left_cancel₀ hnn0
        simp only at this ⊢
        linarith [this]
  · have hd : det3 u v n = -dot n n := by
      rw [det3_eq_dot_crossI, h]
      simp only [dot]; ring
    refine ⟨-a₀, -b₀, ?_⟩
    obtain ⟨x1, x2, x3⟩ := x
    simp only [combo, V3.mk.injEq]
    rw [hd, ha₀, hb₀, h3] at hcr
    refine ⟨?_, ?_, ?_⟩ <;>
      [ (have := hcr.1); (have := hcr.2.1); (have := hcr.2.2) ] <;>
      · apply mul_left_cancel₀ hnn0
        simp only at this ⊢
        linarith [this]

/-- `|a·u + b·v|²` is the binary form of the Gram entries. -/
theorem dot_combo (u v : V3) (a b : Int) :
    dot (combo u v a b) (combo u v a b) = qform2 (dot u u) (dot u v) (dot v v) a b := by
  simp only [combo, dot, qform2]; ring

end Horizon
