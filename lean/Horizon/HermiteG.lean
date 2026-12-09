/-
  Hermite in dimension two for the projected lattice `π_w(Λ)`, `w = B p`, in the `G` metric (`Hermite.lean` over
  `ℤ³` with `dot` replaced by `dotG`; no parity: over `ℤ³` every primitive `p` completes with `det = ±1`).

  `qvG p u = (uᵀGu)(pᵀGp) − (uᵀGp)²` is `sG² · ‖Ψu‖²‖Ψp‖² − ⟪Ψu,Ψp⟫²` (`sG`-scaled `pp · ‖π_w Ψu‖²`).
  The covolume identity picks up `det Gi`:  `qvG u · qvG v − bvG² = ppG · det3² · det Gi`, so a reduced pair has
  `3 A² ≤ 4 · ppG · det Gi`.  And (Cauchy–Binet) `qvG p u = madj (u × p)`: `A` is the squared dual norm of the
  integer normal `u × p` -- exactly the quantity of the planar data.
-/
import Horizon.Hermite
import Horizon.LatDense

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int}

def qvG (G : Sym3) (p u : V3) : Int := dotG G u u * dotG G p p - dotG G u p * dotG G u p
def bvG (G : Sym3) (p u v : V3) : Int := dotG G u v * dotG G p p - dotG G u p * dotG G v p

lemma qvG_eq_gramG (p u v : V3) : qvG G p u = (gramG G p u v).1 := rfl
lemma bvG_eq_gramG (p u v : V3) : bvG G p u v = (gramG G p u v).2.1 := rfl
lemma qvG_eq_gramG' (p u v : V3) : qvG G p v = (gramG G p u v).2.2 := rfl

/-- **Covolume identity** in the `G` metric. -/
lemma qvG_mul_qvG_sub_sq (p u v : V3) :
    qvG G p u * qvG G p v - bvG G p u v * bvG G p u v
      = dotG G p p * (det3 p u v * det3 p u v) * detGi G := by
  simp only [qvG, bvG, dotG, det3, detGi]; ring

/-- **Cauchy–Binet**: `qvG p u = madj (u × p)`. -/
lemma qvG_eq_madj_cross (p u : V3) : qvG G p u = madj G (cross u p) := by
  simp only [qvG, dotG, madj, cross]; ring

/-- `qvG ≥ 0`: Cauchy–Schwarz for the physical vectors `Ψu, Ψp`. -/
lemma qvG_nonneg (L : LatBasis G sG) (hsG : 0 < sG) (p u : V3) : 0 ≤ qvG G p u := by
  have hcs := real_inner_mul_inner_self_le (L.e u) (L.e p)
  rw [L.inner_e, L.inner_e, L.inner_e] at hcs
  have hs0 : (0 : ℝ) < sG := by exact_mod_cast hsG
  have : (0 : ℝ) ≤ ((qvG G p u : Int) : ℝ) := by
    simp only [qvG]; push_cast
    have h2 : ((dotG G u p : Int) : ℝ) / sG * (((dotG G u p : Int) : ℝ) / sG)
        ≤ ((dotG G u u : Int) : ℝ) / sG * (((dotG G p p : Int) : ℝ) / sG) := hcs
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (by positivity)] at h2
    linarith
  exact_mod_cast this

/-- A pair completing `p` to a basis of `ℤ³`. -/
def ValidZG (p u v : V3) : Prop := det3 p u v = 1 ∨ det3 p u v = -1

lemma exists_min_validG (L : LatBasis G sG) (hsG : 0 < sG) {p : V3} (h : ∃ u v, ValidZG p u v) :
    ∃ u v, ValidZG p u v ∧ ∀ u' v', ValidZG p u' v' → qvG G p u ≤ qvG G p u' := by
  classical
  set S : Set ℕ := {n | ∃ u v, ValidZG p u v ∧ (qvG G p u).toNat = n} with hS
  have hne : S.Nonempty := by
    obtain ⟨u, v, hv⟩ := h
    exact ⟨(qvG G p u).toNat, u, v, hv, rfl⟩
  obtain ⟨u, v, hval, hEq⟩ := Nat.sInf_mem hne
  refine ⟨u, v, hval, ?_⟩
  intro u' v' hval'
  have hle : sInf S ≤ (qvG G p u').toNat := Nat.sInf_le ⟨u', v', hval', rfl⟩
  rw [← hEq] at hle
  have h1 : ((qvG G p u).toNat : ℤ) = qvG G p u := Int.toNat_of_nonneg (qvG_nonneg L hsG p u)
  have h2 : ((qvG G p u').toNat : ℤ) = qvG G p u' := Int.toNat_of_nonneg (qvG_nonneg L hsG p u')
  omega

/-- **Hermite in dimension two, `G` metric.**  Some valid pair has `3A² ≤ 4 · ppG · det Gi`. -/
theorem exists_reducedG (L : LatBasis G sG) (hsG : 0 < sG) (hdet : 0 < detGi G) {p : V3}
    (hpp : 0 < dotG G p p) (hex : ∃ u v, ValidZG p u v) :
    ∃ u v : V3, ValidZG p u v ∧ 0 < qvG G p u ∧
      3 * (qvG G p u * qvG G p u) ≤ 4 * dotG G p p * detGi G := by
  obtain ⟨u, v, hd, hmin⟩ := exists_min_validG L hsG hex
  have hdd : det3 p u v * det3 p u v = 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
  have hA0 : 0 < qvG G p u := by
    rcases lt_or_eq_of_le (qvG_nonneg L hsG p u) with h | h
    · exact h
    · exfalso
      have hcov := qvG_mul_qvG_sub_sq (G := G) p u v
      rw [← h, hdd] at hcov
      have : 0 < dotG G p p * 1 * detGi G := by positivity
      nlinarith [mul_self_nonneg (bvG G p u v)]
  set A : ℤ := qvG G p u with hA
  set B : ℤ := bvG G p u v with hB
  set k : ℤ := (2 * B + A) / (2 * A) with hkdef
  set v' : V3 := ⟨v.x - k * u.x, v.y - k * u.y, v.z - k * u.z⟩ with hv'def
  have hdet' : det3 p u v' = det3 p u v := by simp only [det3, hv'def]; ring
  have hB' : bvG G p u v' = B - k * A := by simp only [bvG, qvG, dotG, hv'def, hA, hB]; ring
  have hval' : ValidZG p u v' := by unfold ValidZG; rw [hdet']; exact hd
  have h2A : (0 : ℤ) < 2 * A := by omega
  have hdm := Int.mul_ediv_add_emod (2 * B + A) (2 * A)
  have hr0 : 0 ≤ (2 * B + A) % (2 * A) := Int.emod_nonneg _ (by omega)
  have hr1 : (2 * B + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos _ h2A
  have hBr : 2 * (B - k * A) = (2 * B + A) % (2 * A) - A := by rw [← hkdef] at hdm; linarith
  have hsq : 4 * ((B - k * A) * (B - k * A)) ≤ A * A := by nlinarith [hBr, hr0, hr1]
  have hswap : ValidZG p v' u := by
    unfold ValidZG
    have : det3 p v' u = -det3 p u v' := by simp only [det3]; ring
    rw [this, hdet']
    rcases hd with h | h <;> rw [h] <;> norm_num
  have hAC : A ≤ qvG G p v' := hmin v' u hswap
  have hcov := qvG_mul_qvG_sub_sq (G := G) p u v'
  have hdsq : det3 p u v' * det3 p u v' = 1 := by rw [hdet']; exact hdd
  rw [hdsq, ← hA, hB'] at hcov
  refine ⟨u, v', hval', hA0, ?_⟩
  rw [← hA]
  nlinarith [hcov, hAC, hsq, hA0]

end
end Horizon
