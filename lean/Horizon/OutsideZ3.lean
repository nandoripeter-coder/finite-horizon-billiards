/-
  The trichotomy, with the fourth branch weakened to what the equal-radius configuration can
  actually supply.

  `EveryLineZ3.every_line_blocked_Z3` asks, for `p` outside the index set, for a BASIS of `ℤ³`
  whose projected pair is short (`ShortOutside`).  That is a statement about the lattice alone,
  and `LemmaGMeet` records why it is false here: with `A = λ₁(ℤ³ ∩ p^⊥)² ≤ 101` the Babai
  quantity is at least `1/A ≥ 1/101`, which the budget `4r² = 0.023` cannot absorb at the caps
  the index set uses.  What blocks those directions is the density of the 320 CENTRES along a
  short normal, which no lattice basis sees.

  So the fourth hypothesis is stated as the conclusion itself, for `p` outside the index set, and
  the two routes to it — Babai (`ShortZ3`) and Lemma G (`LemmaGMeet`) — are supplied by the
  instantiation.  `ShortOutside` still implies it, so nothing is lost.
-/
import Horizon.EveryLineZ3

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {Dn : Int} {Bs : List Ball}

/-- The fourth branch, as its own conclusion: every primitive direction the certificate does not
list is blocked, by whatever means. -/
def OutsideBlocked (Dn : Int) (Bs : List Ball) (ds : List Dir) : Prop :=
  ∀ p : V3, p ≠ ⟨0, 0, 0⟩ → (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1 →
    (¬ ∃ d ∈ ds, d.p = p ∨ d.p = V3.neg p) →
    ∀ q : E, ∃ b ∈ Config Dn Bs, ∃ t : ℝ, dist (q + t • p.toE) b.1 < b.2

/-- The Babai hypothesis is one way to get it. -/
theorem outsideBlocked_of_shortOutside (hD : 0 < Dn) {ds : List Dir} {bl : Ball}
    (hbl : bl ∈ Bs) (hrn : 0 < bl.rn) (hrd : 0 < bl.rd)
    (hout : ShortOutside Bs ds bl) : OutsideBlocked Dn Bs ds := by
  intro p hp0 hprim hmem q
  obtain ⟨u, v, hdet, hshort⟩ := hout p hp0 hprim hmem
  exact line_meets_of_short_Z3 hD hbl hrn hrd hp0 hdet hshort q

/-- **The trichotomy, with the fourth branch as a conclusion.** -/
theorem every_line_blocked_Z3' (hD : 0 < Dn) {ds : List Dir} {bl : Ball}
    (hbl : bl ∈ Bs) (hrn : 0 < bl.rn) (hrd : 0 < bl.rd)
    (hcov : CoversLines Dn Bs) (hidx : MeetsIdx Dn Bs ds) (hout : OutsideBlocked Dn Bs ds)
    (q : E) {v : E} (hv : v ≠ 0) :
    ∃ b ∈ Config Dn Bs, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  by_cases hirr : ∀ m : Fin 3 → Int, (∑ i, (m i : ℝ) * v i) = 0 → m = 0
  · exact line_meets_of_irrational hD hbl (by positivity) hirr q
  · push Not at hirr
    obtain ⟨m, hm0, hmne⟩ := hirr
    have hn : V3.ofFin m ≠ ⟨0, 0, 0⟩ := by
      intro h
      apply hmne
      have h0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by
        simpa [V3.ofFin, V3.mk.injEq] using h
      funext i; fin_cases i
      · simpa using h0.1
      · simpa using h0.2.1
      · simpa using h0.2.2
    have hperp : ⟪(V3.ofFin m).toE, v⟫ = 0 := by
      rw [PiLp.inner_apply]
      simpa [Fin.sum_univ_three, mul_comm] using hm0
    by_cases hrat : ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE
    · obtain ⟨p, cc, hp0, hvc⟩ := hrat
      have hc : cc ≠ 0 := by
        rintro rfl; rw [zero_smul] at hvc; exact hv hvc
      obtain ⟨p', g, hgpos, hx, hy, hz, hprim⟩ := exists_primitive p hp0
      have hg0 : (0:ℝ) < (g : ℝ) := by exact_mod_cast hgpos
      have hp'0 : p' ≠ ⟨0, 0, 0⟩ := by
        intro h; apply hp0
        obtain ⟨a, b, c'⟩ := p
        rw [h] at hx hy hz; simp only at hx hy hz; simp [hx, hy, hz]
      have htoE : p.toE = (g : ℝ) • p'.toE := by
        ext i; fin_cases i <;> simp [V3.toE, hx, hy, hz] <;> push_cast <;> ring
      have hvc' : v = (cc * g) • p'.toE := by rw [hvc, htoE, smul_smul]
      have hcg : cc * (g : ℝ) ≠ 0 := mul_ne_zero hc hg0.ne'
      by_cases hmem : ∃ d ∈ ds, d.p = p' ∨ d.p = V3.neg p'
      · obtain ⟨d, hd, hdp⟩ := hmem
        obtain ⟨b0, hb0, N, t, ht⟩ := hidx d hd q
        refine ⟨((Dn : ℝ)⁻¹ • b0.c.toE + N.toE, (b0.rn : ℝ) / b0.rd), ⟨b0, hb0, N, rfl⟩, ?_⟩
        rcases hdp with h | h
        · subst hvc'; exact meets_of_smul hcg ⟨t, by rwa [h] at ht⟩
        · subst hvc'
          refine meets_of_smul hcg ?_
          rw [h] at ht
          exact ⟨-t, by simpa [toE_neg] using ht⟩
      · obtain ⟨b1, hb1, t, ht⟩ := hout p' hp'0 hprim hmem q
        refine ⟨b1, hb1, ?_⟩
        rw [hvc']
        exact meets_of_smul hcg ⟨t, ht⟩
    · exact line_meets_of_planar_of_cover_gen hv hrat
        (fun h => hn (toE_eq_zero h)) hperp (hcov (V3.ofFin m) hn) q

end

end Horizon
