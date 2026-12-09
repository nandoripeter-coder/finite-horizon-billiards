/-
  Unequal radii on a general lattice: the trichotomy with TWO ball lists.  `Bf` (the table) carries the
  certificates; `Bs` (the big subfamily, every ball shrunk to the common radius `ρ = rn/rd`, centres kept) carries
  the planar and tail branches.  A ball of `Bs` sits inside a ball of `Bf` with the same centre, so a line meeting
  `ConfigG Bs` meets `ConfigG Bf`.
-/
import Horizon.EveryLineG

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

/-- Every small ball sits inside a full ball with the same centre. -/
def SubBalls (Bs Bf : List Ball) : Prop :=
  ∀ b ∈ Bs, ∃ b' ∈ Bf, b'.c = b.c ∧ (b.rn : ℝ) / b.rd ≤ (b'.rn : ℝ) / b'.rd

lemma meets_of_sub {D : Int} {Bs Bf : List Ball} (hsub : SubBalls Bs Bf) {q v : E}
    (h : ∃ b ∈ ConfigG L D Bs, ∃ t : ℝ, dist (q + t • v) b.1 < b.2) :
    ∃ b ∈ ConfigG L D Bf, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  obtain ⟨b, ⟨bs, hbs, N, rfl⟩, t, ht⟩ := h
  obtain ⟨bf, hbf, hc, hr⟩ := hsub bs hbs
  exact ⟨_, ⟨bf, hbf, N, rfl⟩, t, by rw [hc]; exact lt_of_lt_of_le ht hr⟩

/-- **The trichotomy for every line, unequal radii.** -/
theorem every_line_blockedG2 (c : TConst) (L : LatBasis c.G c.sG) (hsG : 0 < c.sG) (hdet : 0 < detGi c.G)
    (hD : 0 < c.D) (hQ : 0 < c.Q) (hrn : 0 < c.rn) (hrd : 0 < c.rd)
    {Bf Bs : List Ball} (hsub : SubBalls Bs Bf)
    (hrad : ∀ b ∈ Bs, (b.rn : ℝ) / b.rd = (c.rn : ℝ) / c.rd)
    (hposf : ∀ bl ∈ Bf, 0 < bl.rn ∧ 0 < bl.rd) (hposs : ∀ bl ∈ Bs, 0 < bl.rn ∧ 0 < bl.rd)
    {b0 : Ball} (hb0 : b0 ∈ Bs)
    {ds : List Dir} (hds : ∀ d ∈ ds, checkDirG c.G c.sG c.D Bf d = true)
    {rows : List TRow} (hrows : rows.all (c.rowFor Bs (ds.map Dir.p)) = true)
    (hpos : ∀ x : V3, x ≠ ⟨0, 0, 0⟩ → 0 < dotG c.G x x)
    (R : Nat) (hbox : (boxList R).all (fun m => !primB m || !canonV m
        || !decide (12 * c.sG * c.rn * c.rn * madj c.G m ≤ 7 * c.rd * c.rd * detGi c.G)
        || rows.any (fun r => r.m == m)) = true)
    (mn md : Int) (hmn : 0 < mn) (hmd : 0 < md)
    (hsos : ∀ m : V3, (mn : ℝ) / md * ((m.x : ℝ) ^ 2 + (m.y : ℝ) ^ 2 + (m.z : ℝ) ^ 2) ≤ (madj c.G m : ℝ))
    (hfar : 7 * c.rd * c.rd * detGi c.G * md < 12 * c.sG * c.rn * c.rn * mn * ((R + 1) * (R + 1)))
    (hcov : ∀ m : V3, m ≠ ⟨0, 0, 0⟩ → ∀ s : ℝ, ∃ bl ∈ Bs, ∃ N₀ : V3,
        |s - ⟪L.dualN m, L.ofE ((c.D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫| < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖)
    (q v : E) (hv : v ≠ 0) :
    ∃ b ∈ ConfigG L c.D Bf, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  obtain ⟨w, hw⟩ := L.ofE_surj hdB v
  obtain ⟨y₀, hy₀⟩ := L.ofE_surj hdB q
  have hw0 : w ≠ 0 := by intro h; apply hv; rw [← hw, h, L.ofE_zero]
  rw [← hw, ← hy₀]
  have hr0 : 0 < (b0.rn : ℝ) / b0.rd := by
    obtain ⟨h1, h2⟩ := hposs b0 hb0
    have : (0 : ℝ) < b0.rn := by exact_mod_cast h1
    have : (0 : ℝ) < b0.rd := by exact_mod_cast h2
    positivity
  by_cases hirr : ∀ m : Fin 3 → Int, (∑ i, (m i : ℝ) * w i) = 0 → m = 0
  · exact meets_of_sub L hsub (line_meets_of_irrationalG L hD hb0 hr0 hirr y₀)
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
          obtain ⟨b, hb, N, t, ht⟩ := line_blockedG L hsG hdB hD hposf (hds d hd) (L.ofE y₀)
          refine ⟨_, ⟨b, hb, N, rfl⟩, ?_⟩
          rw [hdp] at ht
          exact meets_of_smul hcg ⟨t, ht⟩
        · obtain ⟨d, hd, hdp⟩ := List.mem_map.1 hm
          obtain ⟨b, hb, N, t, ht⟩ := line_blockedG L hsG hdB hD hposf (hds d hd) (L.ofE y₀)
          refine ⟨_, ⟨b, hb, N, rfl⟩, ?_⟩
          rw [hdp, L.e_neg] at ht
          refine meets_of_smul hcg ⟨-t, ?_⟩
          simpa [neg_smul, smul_neg] using ht
      · push Not at hmem
        obtain ⟨b, hb, t, ht⟩ := outsideBlockedG c L hsG hdet hD hQ hrn hrd hrad hb0 hrows hpos R hbox mn md
          hmn hmd hsos hfar hp'0 hprim hmem (L.ofE y₀)
        exact meets_of_sub L hsub ⟨b, hb, meets_of_smul hcg ⟨t, ht⟩⟩
    · exact meets_of_sub L hsub (line_meets_of_planarG L hdB hw0 hrat hn hperp (hcov (V3.ofFin m) hn) y₀)

end
end Horizon
