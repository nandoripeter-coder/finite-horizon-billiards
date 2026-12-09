/-
  The top of the general-lattice development: physical disjointness and the trichotomy for EVERY line.
  A line `q + t v` of `ℝ³` is pulled back to lattice coordinates (`v = Ψ w`, `q = Ψ y₀`) and split on the rational
  hull of `w`: totally irrational (Kronecker), planar (heights along a dual normal), rational in the certified
  list (`line_blockedG`), rational outside it (`outsideBlockedG`).
-/
import Horizon.OutsideG

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

/-- `‖Ψ x‖² = Q x`. -/
lemma LatBasis.norm_ofE_sq (x : E) : ‖L.ofE x‖ ^ 2 = qG G sG x := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [LatBasis.ofE, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    L.h11, L.h12, L.h13, L.h22, L.h23, L.h33, real_inner_comm L.b1 L.b2, real_inner_comm L.b1 L.b3,
    real_inner_comm L.b2 L.b3, qG]
  ring

/-- **Physical disjointness** from the `G` test (any lattice basis). -/
theorem LatBasis.dist_gt_of_G {D : Int} (hD : 0 < D) {b1 b2 : Ball} (N1 N2 : V3)
    (hG : ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2
      < qG G sG ((D : ℝ)⁻¹ • (sep D b1 b2 ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩).toE))
    (hr : 0 ≤ (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) :
    (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd
      < dist (L.ofE ((D : ℝ)⁻¹ • b1.c.toE) + L.e N1) (L.ofE ((D : ℝ)⁻¹ • b2.c.toE) + L.e N2) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hkey : (L.ofE ((D : ℝ)⁻¹ • b1.c.toE) + L.e N1) - (L.ofE ((D : ℝ)⁻¹ • b2.c.toE) + L.e N2)
      = L.ofE ((D : ℝ)⁻¹ • (sep D b1 b2 ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩).toE) := by
    rw [← L.ofE_toE N1, ← L.ofE_toE N2]
    simp only [← L.ofE_add, ← L.ofE_sub]
    congr 1
    ext i; fin_cases i <;> · simp [V3.toE, sep]; field_simp; ring
  rw [dist_eq_norm, hkey]
  have hsq : ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2
      < ‖L.ofE ((D : ℝ)⁻¹ • (sep D b1 b2 ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩).toE)‖ ^ 2 := by
    rw [L.norm_ofE_sq]; exact hG
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

lemma LatBasis.e_neg (p : V3) : L.e (V3.neg p) = -L.e p := by
  ext i; simp only [LatBasis.e_apply, V3.neg, PiLp.neg_apply]; push_cast; ring

lemma LatBasis.ofE_zero : L.ofE 0 = 0 := by simp [LatBasis.ofE]

/-- **The trichotomy for every line** (general lattice, equal radii). -/
theorem every_line_blockedG (c : TConst) (L : LatBasis c.G c.sG) (hsG : 0 < c.sG) (hdet : 0 < detGi c.G)
    (hD : 0 < c.D) (hQ : 0 < c.Q) (hrn : 0 < c.rn) (hrd : 0 < c.rd)
    {balls : List Ball} (hrad : ∀ b ∈ balls, (b.rn : ℝ) / b.rd = (c.rn : ℝ) / c.rd)
    (hposb : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd)
    {b0 : Ball} (hb0 : b0 ∈ balls)
    {ds : List Dir} (hds : ∀ d ∈ ds, checkDirG c.G c.sG c.D balls d = true)
    {rows : List TRow} (hrows : rows.all (c.rowFor balls (ds.map Dir.p)) = true)
    (hpos : ∀ x : V3, x ≠ ⟨0, 0, 0⟩ → 0 < dotG c.G x x)
    (R : Nat) (hbox : (boxList R).all (fun m => !primB m || !canonV m
        || !decide (12 * c.sG * c.rn * c.rn * madj c.G m ≤ 7 * c.rd * c.rd * detGi c.G)
        || rows.any (fun r => r.m == m)) = true)
    (mn md : Int) (hmn : 0 < mn) (hmd : 0 < md)
    (hsos : ∀ m : V3, (mn : ℝ) / md * ((m.x : ℝ) ^ 2 + (m.y : ℝ) ^ 2 + (m.z : ℝ) ^ 2) ≤ (madj c.G m : ℝ))
    (hfar : 7 * c.rd * c.rd * detGi c.G * md < 12 * c.sG * c.rn * c.rn * mn * ((R + 1) * (R + 1)))
    (hcov : ∀ m : V3, m ≠ ⟨0, 0, 0⟩ → ∀ s : ℝ, ∃ bl ∈ balls, ∃ N₀ : V3,
        |s - ⟪L.dualN m, L.ofE ((c.D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫| < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖)
    (q v : E) (hv : v ≠ 0) :
    ∃ b ∈ ConfigG L c.D balls, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  obtain ⟨w, hw⟩ := L.ofE_surj hdB v
  obtain ⟨y₀, hy₀⟩ := L.ofE_surj hdB q
  have hw0 : w ≠ 0 := by intro h; apply hv; rw [← hw, h, L.ofE_zero]
  rw [← hw, ← hy₀]
  have hr0 : 0 < (b0.rn : ℝ) / b0.rd := by
    obtain ⟨h1, h2⟩ := hposb b0 hb0
    have : (0 : ℝ) < b0.rn := by exact_mod_cast h1
    have : (0 : ℝ) < b0.rd := by exact_mod_cast h2
    positivity
  by_cases hirr : ∀ m : Fin 3 → Int, (∑ i, (m i : ℝ) * w i) = 0 → m = 0
  · exact line_meets_of_irrationalG L hD hb0 hr0 hirr y₀
  · push Not at hirr
    obtain ⟨m, hm0, hmne⟩ := hirr
    have hn : V3.ofFin m ≠ ⟨0, 0, 0⟩ := by
      intro h; apply hmne
      have h0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by simpa [V3.ofFin, V3.mk.injEq] using h
      funext i; fin_cases i
      · simpa using h0.1
      · simpa using h0.2.1
      · simpa using h0.2.2
    have hperp : ⟪(V3.ofFin m).toE, w⟫ = 0 := by
      rw [PiLp.inner_apply]; simpa [Fin.sum_univ_three, mul_comm] using hm0
    by_cases hrat : ∃ (p : V3) (cc : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ w = cc • p.toE
    · obtain ⟨p, cc, hp0, hwc⟩ := hrat
      have hc : cc ≠ 0 := by rintro rfl; rw [zero_smul] at hwc; exact hw0 hwc
      obtain ⟨p', g, hgpos, hx, hy, hz, hprim⟩ := exists_primitive p hp0
      have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgpos
      have hp'0 : p' ≠ ⟨0, 0, 0⟩ := ne_zero_of_prim hprim
      have hpg : L.e p = (g : ℝ) • L.e p' := by
        ext i; simp only [LatBasis.e_apply, hx, hy, hz, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
      have hψ : L.ofE w = (cc * g) • L.e p' := by
        rw [hwc, L.ofE_smul, L.ofE_toE, hpg, smul_smul]
      have hcg : cc * (g : ℝ) ≠ 0 := mul_ne_zero hc hg0.ne'
      rw [hψ]
      by_cases hmem : p' ∈ ds.map Dir.p ∨ V3.neg p' ∈ ds.map Dir.p
      · rcases hmem with hm | hm
        · obtain ⟨d, hd, hdp⟩ := List.mem_map.1 hm
          obtain ⟨b, hb, N, t, ht⟩ := line_blockedG L hsG hdB hD hposb (hds d hd) (L.ofE y₀)
          refine ⟨_, ⟨b, hb, N, rfl⟩, ?_⟩
          rw [hdp] at ht
          exact meets_of_smul hcg ⟨t, ht⟩
        · obtain ⟨d, hd, hdp⟩ := List.mem_map.1 hm
          obtain ⟨b, hb, N, t, ht⟩ := line_blockedG L hsG hdB hD hposb (hds d hd) (L.ofE y₀)
          refine ⟨_, ⟨b, hb, N, rfl⟩, ?_⟩
          rw [hdp, L.e_neg] at ht
          refine meets_of_smul hcg ⟨-t, ?_⟩
          simpa [neg_smul, smul_neg] using ht
      · push Not at hmem
        obtain ⟨b, hb, t, ht⟩ := outsideBlockedG c L hsG hdet hD hQ hrn hrd hrad hb0 hrows hpos R hbox mn md
          hmn hmd hsos hfar hp'0 hprim hmem (L.ofE y₀)
        exact ⟨b, hb, meets_of_smul hcg ⟨t, ht⟩⟩
    · exact line_meets_of_planarG L hdB hw0 hrat hn hperp (hcov (V3.ofFin m) hn) y₀

end
end Horizon
