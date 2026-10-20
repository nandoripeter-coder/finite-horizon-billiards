/-
  The ℤ³ trichotomy: the case split, for a configuration with no FCC family.

  `Reduction.every_line_blocked` needs `FccIn B`, which an equal-radius configuration cannot
  satisfy.  This is the same case split with the FCC-specific inputs replaced:

    * `dim V(v) = 3`  — `line_meets_of_irrational`, already generic: one ball suffices;
    * `dim V(v) = 2`  — `line_meets_of_planar_of_cover`, already generic in the ball list: it
      takes the one-dimensional covering as a HYPOTHESIS rather than deriving it from FCC;
    * `dim V(v) = 1`, `p` in the index set — the certificate;
    * `dim V(v) = 1`, `p` outside — `ShortZ3.line_meets_of_short_Z3`.

  So the trichotomy is parameterised by four hypotheses, one per branch, and the equal-radius
  configuration supplies them from `Dense.lean`, `FullEq.lean` and the Babai bound.
-/
import Horizon.ShortZ3
import Horizon.PlanarGen

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {Dn : Int} {Bs : List Ball}

/-- The one-dimensional covering, as a hypothesis rather than an FCC consequence. -/
def CoversLines (Dn : Int) (Bs : List Ball) : Prop :=
  ∀ n : V3, n ≠ ⟨0, 0, 0⟩ → ∀ s : ℝ, ∃ bl ∈ Bs, ∃ N₀ : V3,
    |s - ⟪(Dn : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((bl.rn : ℝ) / bl.rd) * ‖n.toE‖

/-- The rational directions the certificate covers. -/
def MeetsIdx (Dn : Int) (Bs : List Ball) (ds : List Dir) : Prop :=
  ∀ d ∈ ds, ∀ q : E, ∃ bl ∈ Bs, ∃ (N : V3) (t : ℝ),
    dist (q + t • d.p.toE) ((Dn : ℝ)⁻¹ • bl.c.toE + N.toE) < (bl.rn : ℝ) / bl.rd

/-- The Babai hypothesis for the directions the certificate does not cover. -/
def ShortOutside (Bs : List Ball) (ds : List Dir) (bl : Ball) : Prop :=
  ∀ p : V3, p ≠ ⟨0, 0, 0⟩ → (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1 →
    (¬ ∃ d ∈ ds, d.p = p ∨ d.p = V3.neg p) →
    ∃ u v : V3, det3 p u v ≠ 0 ∧
      ‖projP p.toE u.toE‖ ^ 2 + ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
        < 4 * ((bl.rn : ℝ) / bl.rd) ^ 2

/-- **The trichotomy, without FCC.**  Given the four branch hypotheses, no line of `ℝ³` is free. -/
theorem every_line_blocked_Z3 (hD : 0 < Dn) {ds : List Dir} {bl : Ball}
    (hbl : bl ∈ Bs) (hrn : 0 < bl.rn) (hrd : 0 < bl.rd)
    (hcov : CoversLines Dn Bs) (hidx : MeetsIdx Dn Bs ds) (hout : ShortOutside Bs ds bl)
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
    · -- rational: reduce to a primitive direction, then split on the index set
      obtain ⟨p, cc, hp0, hvc⟩ := hrat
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
      · obtain ⟨u, w, hdet, hshort⟩ := hout p' hp'0 hprim hmem
        obtain ⟨b1, hb1, t, ht⟩ :=
          line_meets_of_short_Z3 hD hbl hrn hrd hp'0 hdet hshort q
        refine ⟨b1, hb1, ?_⟩
        rw [hvc']
        exact meets_of_smul hcg ⟨t, ht⟩
    · exact line_meets_of_planar_of_cover_gen hv hrat
        (fun h => hn (toE_eq_zero h)) hperp (hcov (V3.ofFin m) hn) q

end

end Horizon
