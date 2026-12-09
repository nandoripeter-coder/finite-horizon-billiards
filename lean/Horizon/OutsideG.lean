/-
  The rational branch outside the index set, assembled (general lattice, equal radii `rn/rd`): every primitive
  direction `p` that the certificate list `dirsP` does not contain (up to sign) is blocked.

  Babai if the reduced pair's `A` clears the Theorem-A′ threshold; otherwise the short normal `m = u × p`, made
  primitive and canonical, has a row (box check + SOS bound on `madj`), and then Lemma 4.2 outside its cap, or
  the cap's completeness check inside it (which would list `p`).
-/
import Horizon.TailG

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

set_option maxHeartbeats 4000000 in
theorem outsideBlockedG (c : TConst) (L : LatBasis c.G c.sG) (hsG : 0 < c.sG) (hdet : 0 < detGi c.G)
    (hD : 0 < c.D) (hQ : 0 < c.Q) (hrn : 0 < c.rn) (hrd : 0 < c.rd)
    {balls : List Ball} (hrad : ∀ b ∈ balls, (b.rn : ℝ) / b.rd = (c.rn : ℝ) / c.rd)
    {b0 : Ball} (hb0 : b0 ∈ balls)
    {dirsP : List V3} {rows : List TRow} (hrows : rows.all (c.rowFor balls dirsP) = true)
    (hpos : ∀ x : V3, x ≠ ⟨0, 0, 0⟩ → 0 < dotG c.G x x)
    (R : Nat) (hbox : (boxList R).all (fun m => !primB m || !canonV m
        || !decide (12 * c.sG * c.rn * c.rn * madj c.G m ≤ 7 * c.rd * c.rd * detGi c.G)
        || rows.any (fun r => r.m == m)) = true)
    (mn md : Int) (hmn : 0 < mn) (hmd : 0 < md)
    (hsos : ∀ m : V3, (mn : ℝ) / md * ((m.x : ℝ) ^ 2 + (m.y : ℝ) ^ 2 + (m.z : ℝ) ^ 2) ≤ (madj c.G m : ℝ))
    (hfar : 7 * c.rd * c.rd * detGi c.G * md < 12 * c.sG * c.rn * c.rn * mn * ((R + 1) * (R + 1)))
    {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩) (hpprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hnot : p ∉ dirsP ∧ V3.neg p ∉ dirsP) (q : E) :
    ∃ b ∈ ConfigG L c.D balls, ∃ t : ℝ, dist (q + t • L.e p) b.1 < b.2 := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  have hpp : 0 < dotG c.G p p := hpos p hp0
  have hs0 : (0 : ℝ) < c.sG := by exact_mod_cast hsG
  have hpE : ⟪L.e p, L.e p⟫ ≠ 0 := by rw [L.inner_e]; positivity
  have hrr : 0 < (c.rn : ℝ) / c.rd := by
    have : (0 : ℝ) < c.rn := by exact_mod_cast hrn
    have : (0 : ℝ) < c.rd := by exact_mod_cast hrd
    positivity
  have hmadj_pos : ∀ m : V3, m ≠ ⟨0, 0, 0⟩ → 0 < madj c.G m := by
    intro m hm
    have h1 := hsos m
    have hsq : (0 : ℝ) < (m.x : ℝ) ^ 2 + (m.y : ℝ) ^ 2 + (m.z : ℝ) ^ 2 := by
      by_contra hcon; push Not at hcon
      apply hm
      have hx : (m.x : ℝ) = 0 := by nlinarith [sq_nonneg (m.x : ℝ), sq_nonneg (m.y : ℝ), sq_nonneg (m.z : ℝ)]
      have hy : (m.y : ℝ) = 0 := by nlinarith [sq_nonneg (m.x : ℝ), sq_nonneg (m.y : ℝ), sq_nonneg (m.z : ℝ)]
      have hz : (m.z : ℝ) = 0 := by nlinarith [sq_nonneg (m.x : ℝ), sq_nonneg (m.y : ℝ), sq_nonneg (m.z : ℝ)]
      have : m.x = 0 ∧ m.y = 0 ∧ m.z = 0 := ⟨by exact_mod_cast hx, by exact_mod_cast hy, by exact_mod_cast hz⟩
      obtain ⟨x, y, z⟩ := m; simp only at this; simp [this.1, this.2.1, this.2.2]
    have : (0 : ℝ) < (madj c.G m : ℝ) := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  rcases babai_or_short_normalG L hsG hdet hdB hrn hrd hpprim hpp with ⟨u, v, hdet3, hshort⟩ | ⟨m, hm0, hmp, hsmall⟩
  · have h0 := hrad b0 hb0
    exact line_meets_of_shortG L hdB hb0 hdet3 hpE (by rw [h0]; exact hshort) (by rw [h0]; exact hrr.le) q
  · -- primitive, canonical normal
    obtain ⟨m', g, hg, hx, hy, hz, hm'prim⟩ := exists_primitive m hm0
    have hm'0 : m' ≠ ⟨0, 0, 0⟩ := ne_zero_of_prim hm'prim
    have hmadj_scale : madj c.G m = g * g * madj c.G m' := by simp only [madj, hx, hy, hz]; ring
    have hpm' : dot p m' = 0 := by
      have : dot p m = g * dot p m' := by simp only [dot, hx, hy, hz]; ring
      rw [this] at hmp
      rcases mul_eq_zero.1 hmp with h | h
      · omega
      · exact h
    have hsmall' : 12 * c.sG * c.rn * c.rn * madj c.G m' ≤ 7 * c.rd * c.rd * detGi c.G := by
      have hM' : 0 < madj c.G m' := hmadj_pos m' hm'0
      have hgg : 1 ≤ g * g := by nlinarith
      have hk : 0 < 12 * c.sG * c.rn * c.rn := by positivity
      have hle : madj c.G m' ≤ madj c.G m := by rw [hmadj_scale]; nlinarith [hM', hgg]
      have := mul_le_mul_of_nonneg_left hle hk.le
      linarith
    -- choose the canonical sign
    obtain ⟨m'', hm''canon, hm''prim, hpm'', hmadj'', hm''0⟩ :
        ∃ m'' : V3, canonV m'' = true ∧ (Int.gcd (Int.gcd m''.x m''.y : ℤ) m''.z : ℤ) = 1 ∧ dot p m'' = 0
          ∧ madj c.G m'' = madj c.G m' ∧ m'' ≠ ⟨0, 0, 0⟩ := by
      rcases canon_or_neg hm'0 with hc | hc
      · exact ⟨m', hc, hm'prim, hpm', rfl, hm'0⟩
      · refine ⟨V3.neg m', hc, prim_neg hm'prim, ?_, ?_, ?_⟩
        · simp only [dot, V3.neg] at hpm' ⊢; linarith
        · simp only [madj, V3.neg]; ring
        · intro h; apply hm'0; obtain ⟨x, y, z⟩ := m'; simp only [V3.neg, V3.mk.injEq] at h ⊢; omega
    have hsmall'' : 12 * c.sG * c.rn * c.rn * madj c.G m'' ≤ 7 * c.rd * c.rd * detGi c.G := by
      rw [hmadj'']; exact hsmall'
    -- it lies in the box, hence has a row
    have hinbox : |m''.x| ≤ R ∧ |m''.y| ≤ R ∧ |m''.z| ≤ R := by
      by_contra hcon
      have h3 : ¬ (|m''.x| ≤ R) ∨ ¬ (|m''.y| ≤ R) ∨ ¬ (|m''.z| ≤ R) := by tauto
      have key : ∀ a : Int, ¬ (|a| ≤ R) → ((R : ℝ) + 1) ^ 2 ≤ (a : ℝ) ^ 2 := by
        intro a ha
        have : (R : Int) + 1 ≤ |a| := by omega
        have : ((R : ℝ) + 1) ≤ |(a : ℝ)| := by exact_mod_cast this
        nlinarith [abs_nonneg (a : ℝ), sq_abs (a : ℝ)]
      have hsq : ((R : ℝ) + 1) ^ 2 ≤ (m''.x : ℝ) ^ 2 + (m''.y : ℝ) ^ 2 + (m''.z : ℝ) ^ 2 := by
        rcases h3 with h | h | h
        · nlinarith [key _ h, sq_nonneg (m''.y : ℝ), sq_nonneg (m''.z : ℝ)]
        · nlinarith [key _ h, sq_nonneg (m''.x : ℝ), sq_nonneg (m''.z : ℝ)]
        · nlinarith [key _ h, sq_nonneg (m''.x : ℝ), sq_nonneg (m''.y : ℝ)]
      have hmdR : (0 : ℝ) < md := by exact_mod_cast hmd
      have hmnR : (0 : ℝ) < mn := by exact_mod_cast hmn
      have hlow : (mn : ℝ) / md * ((R : ℝ) + 1) ^ 2 ≤ (madj c.G m'' : ℝ) :=
        le_trans (by gcongr) (hsos m'')
      have hfarR : 7 * (c.rd : ℝ) * c.rd * detGi c.G * md < 12 * (c.sG : ℝ) * c.rn * c.rn * mn * (((R : ℝ) + 1) * ((R : ℝ) + 1)) := by
        exact_mod_cast hfar
      have hsmallR : 12 * (c.sG : ℝ) * c.rn * c.rn * (madj c.G m'' : ℝ) ≤ 7 * (c.rd : ℝ) * c.rd * detGi c.G := by
        exact_mod_cast hsmall''
      have h1 : (mn : ℝ) * ((R : ℝ) + 1) ^ 2 ≤ md * (madj c.G m'' : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hmdR] at hlow; linarith
      have hk : (0 : ℝ) < 12 * (c.sG : ℝ) * c.rn * c.rn := by
        have : (0 : ℝ) < c.rn := by exact_mod_cast hrn
        positivity
      nlinarith [h1, hk, hfarR, hsmallR, hmdR]
    have hmem := mem_boxList hinbox.1 hinbox.2.1 hinbox.2.2
    have hbx := List.all_eq_true.mp hbox m'' hmem
    have hp' : primB m'' = true := by simp [primB, hm''prim]
    have hdec : decide (12 * c.sG * c.rn * c.rn * madj c.G m'' ≤ 7 * c.rd * c.rd * detGi c.G) = true :=
      decide_eq_true hsmall''
    simp only [hp', hm''canon, hdec, Bool.not_true, Bool.false_or] at hbx
    obtain ⟨r, hr, hrm'⟩ := List.any_eq_true.mp hbx
    have hrm : r.m = m'' := beq_iff_eq.mp hrm'
    have hrow := List.all_eq_true.mp hrows r hr
    subst hrm
    have hperp' : dot p r.m = 0 := hpm''
    by_cases hcap : c.capNum r < dotG c.G p p * c.Qcap r
    · -- Lemma 4.2
      have hbud := c.budget_of_out_cap r hsG hdet hrd (hmadj_pos r.m hm''0) hpp hD hQ hcap
      refine line_meets_of_lemmaGG L hsG hdet hrad hrr hpprim hpp hm''0
        (by simp only [dot] at hperp' ⊢; linarith)
        (((c.aN r : Int) : ℝ) / (c.aD : Int)) (c.cover_alpha L hsG hdet hD hQ hrow hm''prim) hbud q
    · -- inside the cap: listed
      push Not at hcap
      exfalso
      rcases c.listed_of_in_capT hrow hm''prim hp0 hpprim hperp' hcap hpos with h | h
      · exact hnot.1 h
      · exact hnot.2 h

end
end Horizon
