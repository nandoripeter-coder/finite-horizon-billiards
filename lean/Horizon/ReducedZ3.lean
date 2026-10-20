/-
  Gauss reduction over `ℤ³`, without the parity bookkeeping.

  `Hermite.exists_reduced` reduces a valid pair for the FCC lattice: `Valid` carries
  `evenSum u ∧ evenSum v` alongside the determinant condition, and the proof has to re-establish
  `evenSum` after the rounding step `v' = v - k·u`.  Over `ℤ³` there is no parity side condition,
  so `ValidZ` is the determinant alone and that step simply disappears.

  Everything else — the well-ordering that picks a minimal `A`, the single rounding step, the
  bound `4B'² ≤ A²`, and the Hermite conclusion `3A² ≤ 4·pp·e²` — is unchanged from the FCC
  proof, deliberately.
-/
import Horizon.KeyZ3

namespace Horizon

/-- A completion of `p` to a basis with determinant `±e`.  No parity condition: this is `ℤ³`. -/
def ValidZ (p : V3) (e : ℤ) (u v : V3) : Prop := det3 p u v = e ∨ det3 p u v = -e

/-- A valid pair whose `A` is least. -/
lemma exists_min_validZ {p : V3} {e : ℤ} (h : ∃ u v, ValidZ p e u v) :
    ∃ u v, ValidZ p e u v ∧ ∀ u' v', ValidZ p e u' v' → qv p u ≤ qv p u' := by
  classical
  set S : Set ℕ := {n | ∃ u v, ValidZ p e u v ∧ (qv p u).toNat = n} with hS
  have hne : S.Nonempty := by
    obtain ⟨u, v, hv⟩ := h
    exact ⟨(qv p u).toNat, u, v, hv, rfl⟩
  obtain ⟨u, v, hval, hEq⟩ := Nat.sInf_mem hne
  refine ⟨u, v, hval, ?_⟩
  intro u' v' hval'
  have hle : sInf S ≤ (qv p u').toNat := Nat.sInf_le ⟨u', v', hval', rfl⟩
  rw [← hEq] at hle
  have h1 : ((qv p u).toNat : ℤ) = qv p u := Int.toNat_of_nonneg (qv_nonneg p u)
  have h2 : ((qv p u').toNat : ℤ) = qv p u' := Int.toNat_of_nonneg (qv_nonneg p u')
  omega

/-- **Hermite in dimension two, over the FCC lattice.**  Some valid pair has
`3A² ≤ 4·pp·e²` -- the shorter side of a reduced basis is at most `(4/3)^{1/4}` times the square
root of the covolume. -/
theorem exists_reducedZ {p : V3} {e : ℤ} (he : e ≠ 0) (hex : ∃ u v, ValidZ p e u v) :
    ∃ u v : V3, ValidZ p e u v ∧ 0 < qv p u ∧
      3 * (qv p u * qv p u) ≤ 4 * dot p p * (e * e) := by
  obtain ⟨u, v, hval, hmin⟩ := exists_min_validZ hex
  have hd := hval
  have hA0 : 0 < qv p u := by
    rcases lt_or_eq_of_le (qv_nonneg p u) with h | h
    · exact h
    · exfalso
      have hz := det3_eq_zero_of_qv_eq_zero h.symm v
      rcases hd with hh | hh <;> rw [hz] at hh <;> omega
  -- one rounding step: `k` is the nearest integer to `B / A`
  set A : ℤ := qv p u with hA
  set B : ℤ := bv p u v with hB
  set k : ℤ := (2 * B + A) / (2 * A) with hkdef
  set v' : V3 := ⟨v.x - k * u.x, v.y - k * u.y, v.z - k * u.z⟩ with hv'def
  have hdet' : det3 p u v' = det3 p u v := by simp only [det3, hv'def]; ring
  have hB' : bv p u v' = B - k * A := by simp only [bv, qv, dot, hv'def, hA, hB]; ring
  have hval' : ValidZ p e u v' := by
    show det3 p u v' = e ∨ det3 p u v' = -e
    rw [hdet']; exact hd
  -- the rounding bound `4B'² ≤ A²`
  have h2A : (0 : ℤ) < 2 * A := by omega
  have hdm := Int.mul_ediv_add_emod (2 * B + A) (2 * A)
  have hr0 : 0 ≤ (2 * B + A) % (2 * A) := Int.emod_nonneg _ (by omega)
  have hr1 : (2 * B + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos _ h2A
  have hBr : 2 * (B - k * A) = (2 * B + A) % (2 * A) - A := by
    rw [← hkdef] at hdm; linarith
  have hsq : 4 * ((B - k * A) * (B - k * A)) ≤ A * A := by nlinarith [hBr, hr0, hr1]
  -- minimality, applied to the swapped pair
  have hswap : ValidZ p e v' u := by
    show det3 p v' u = e ∨ det3 p v' u = -e
    have : det3 p v' u = -det3 p u v' := by simp only [det3]; ring
    rw [this, hdet']
    rcases hd with h | h <;> rw [h] <;> omega
  have hAC : A ≤ qv p v' := hmin v' u hswap
  -- the covolume identity for the new pair
  have hcov := qv_mul_qv_sub_sq p u v'
  have hdsq : det3 p u v' * det3 p u v' = e * e := by
    rw [hdet']; rcases hd with h | h <;> (rw [h]; try ring)
  rw [hdsq, ← hA, hB'] at hcov
  refine ⟨u, v', hval', hA0, ?_⟩
  rw [← hA]
  nlinarith [hcov, hAC, hsq, hA0]

end Horizon
