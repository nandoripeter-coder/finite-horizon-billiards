/-
  The rational branch outside the index set, part 1 (general lattice): Babai rounding (`ShortZ3.lean` with
  `toE ↦ L.e`), and the dichotomy behind Theorem A′: for a primitive direction `p`, a reduced pair `(u, v)` either
  makes Babai cover (when `A = qvG p u = madj (u × p)` is large: `7 rd² det Gi < 12 sG rn² A`), or exhibits the
  short integer normal `m = u × p ⊥ p` with `madj m = A` below that threshold.
-/
import Horizon.HermiteG
import Horizon.LatTrich

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

/-- **Babai, general lattice.**  If `(p,u,v)` is a basis whose projected pair is short, every line of direction
`Ψ p` meets a translate of the single ball `bl`. -/
theorem line_meets_of_shortG (hdB : dete L.b1 L.b2 L.b3 ≠ 0) {D : Int} {balls : List Ball} {bl : Ball}
    (hbl : bl ∈ balls) {p u v : V3} (hdet : det3 p u v ≠ 0) (hpE : ⟪L.e p, L.e p⟫ ≠ 0)
    (hshort : ‖projP (L.e p) (L.e u)‖ ^ 2 + ‖projP (projP (L.e p) (L.e u)) (projP (L.e p) (L.e v))‖ ^ 2
      < 4 * ((bl.rn : ℝ) / bl.rd) ^ 2) (hr : 0 ≤ (bl.rn : ℝ) / bl.rd) (q : E) :
    ∃ b ∈ ConfigG L D balls, ∃ t : ℝ, dist (q + t • L.e p) b.1 < b.2 := by
  have hdne : dete (L.e p) (L.e u) (L.e v) ≠ 0 := by
    rw [L.dete_e]; exact mul_ne_zero (by exact_mod_cast hdet) hdB
  set U : E := projP (L.e p) (L.e u) with hUdef
  set V : E := projP (L.e p) (L.e v) with hVdef
  set c : E := L.ofE ((D : ℝ)⁻¹ • bl.c.toE) with hcdef
  set y : E := projP (L.e p) (q - c) with hydef
  set A : ℝ := dete (L.e p) (q - c) (L.e v) / dete (L.e p) (L.e u) (L.e v) with hA
  set B : ℝ := dete (L.e p) (L.e u) (q - c) / dete (L.e p) (L.e u) (L.e v) with hB
  have hycoord : y = A • U + B • V := by rw [hydef, projP_mem_span hdne hpE (q - c)]; rfl
  obtain ⟨k, m, hkm⟩ := exists_round_near U V hycoord
  have hlt : ‖y - ((k : ℝ) • U + (m : ℝ) • V)‖ < (bl.rn : ℝ) / bl.rd := by
    have hsq : ‖y - ((k : ℝ) • U + (m : ℝ) • V)‖ ^ 2 < ((bl.rn : ℝ) / bl.rd) ^ 2 := by
      nlinarith [hkm, hshort]
    exact lt_of_pow_lt_pow_left₀ 2 hr hsq
  set w : V3 := V3.add (V3.zsmul k u) (V3.zsmul m v) with hw
  refine ⟨(c + L.e w, (bl.rn : ℝ) / bl.rd), ⟨bl, hbl, w, rfl⟩, ?_⟩
  refine (line_meets_ball_iff hpE q _ _).2 ?_
  have hwE : L.e w = (k : ℝ) • L.e u + (m : ℝ) • L.e v := by
    simp only [hw, L.e_add, L.e_zsmul]
  have hcentre : projP (L.e p) (c + L.e w) = projP (L.e p) c + ((k : ℝ) • U + (m : ℝ) • V) := by
    rw [projP_add, hwE]
    simp only [projP_add, projP_smul, hUdef, hVdef]
  rw [projP_sub, hcentre]
  have : projP (L.e p) q - (projP (L.e p) c + ((k : ℝ) • U + (m : ℝ) • V))
      = y - ((k : ℝ) • U + (m : ℝ) • V) := by
    rw [hydef, projP_sub]; module
  rw [this]
  exact hlt

/-- The plane Gram of `U = π Ψu`, `V = π Ψv`, from the bridge. -/
lemma plane_grams (hsG : 0 < sG) {p : V3} (hpp : 0 < dotG G p p) (u v : V3) :
    ‖projP (L.e p) (L.e u)‖ ^ 2 = ((qvG G p u : Int) : ℝ) / ((dotG G p p * sG : Int) : ℝ) ∧
    ‖projP (L.e p) (L.e v)‖ ^ 2 = ((qvG G p v : Int) : ℝ) / ((dotG G p p * sG : Int) : ℝ) ∧
    ⟪projP (L.e p) (L.e u), projP (L.e p) (L.e v)⟫
      = ((bvG G p u v : Int) : ℝ) / ((dotG G p p * sG : Int) : ℝ) := by
  have hP : (0 : ℝ) < ((dotG G p p * sG : Int) : ℝ) := by exact_mod_cast mul_pos hpp hsG
  have b10 := L.gram_bridgeG hsG p u v hpp.ne' 1 0
  have b01 := L.gram_bridgeG hsG p u v hpp.ne' 0 1
  have b11 := L.gram_bridgeG hsG p u v hpp.ne' 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at b10 b01 b11
  have hU : ‖projP (L.e p) (L.e u)‖ ^ 2 = ((qvG G p u : Int) : ℝ) / ((dotG G p p * sG : Int) : ℝ) := by
    rw [eq_div_iff hP.ne', mul_comm, qvG_eq_gramG p u v]; linarith
  have hV : ‖projP (L.e p) (L.e v)‖ ^ 2 = ((qvG G p v : Int) : ℝ) / ((dotG G p p * sG : Int) : ℝ) := by
    rw [eq_div_iff hP.ne', mul_comm, qvG_eq_gramG' p u v]; linarith
  refine ⟨hU, hV, ?_⟩
  have hsum : ‖projP (L.e p) (L.e u) + projP (L.e p) (L.e v)‖ ^ 2
      = ‖projP (L.e p) (L.e u)‖ ^ 2 + 2 * ⟪projP (L.e p) (L.e u), projP (L.e p) (L.e v)⟫
        + ‖projP (L.e p) (L.e v)‖ ^ 2 := norm_add_sq_real _ _
  rw [eq_div_iff hP.ne', bvG_eq_gramG p u v]
  rw [hsum] at b11
  rw [hU, hV] at b11
  field_simp at b11
  rw [qvG_eq_gramG p u v, qvG_eq_gramG' p u v] at b11
  nlinarith [b11]

/-- **The dichotomy behind Theorem A′.** -/
theorem babai_or_short_normalG (hsG : 0 < sG) (hdet : 0 < detGi G) (hdB : dete L.b1 L.b2 L.b3 ≠ 0)
    {rn rd : Int} (hrn : 0 < rn) (hrd : 0 < rd)
    {p : V3} (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) (hpp : 0 < dotG G p p) :
    (∃ u v : V3, det3 p u v ≠ 0 ∧
        ‖projP (L.e p) (L.e u)‖ ^ 2 + ‖projP (projP (L.e p) (L.e u)) (projP (L.e p) (L.e v))‖ ^ 2
          < 4 * ((rn : ℝ) / rd) ^ 2)
      ∨ (∃ m : V3, m ≠ ⟨0, 0, 0⟩ ∧ dot p m = 0 ∧ 12 * sG * rn * rn * madj G m ≤ 7 * rd * rd * detGi G) := by
  obtain ⟨u₀, v₀, h₀⟩ := exists_completion hprim
  obtain ⟨u, v, hval, hA0, hherm⟩ := exists_reducedG L hsG hdet hpp ⟨u₀, v₀, Or.inl h₀⟩
  have hdd : det3 p u v * det3 p u v = 1 := by rcases hval with h | h <;> rw [h] <;> norm_num
  have hdne : det3 p u v ≠ 0 := by intro h; rw [h] at hdd; simp at hdd
  by_cases hbig : 7 * rd * rd * detGi G < 12 * sG * rn * rn * qvG G p u
  · left
    refine ⟨u, v, hdne, ?_⟩
    obtain ⟨hU, hV, hUV⟩ := plane_grams L hsG hpp u v
    have hP : (0 : ℝ) < ((dotG G p p * sG : Int) : ℝ) := by exact_mod_cast mul_pos hpp hsG
    have hAR : (0 : ℝ) < ((qvG G p u : Int) : ℝ) := by exact_mod_cast hA0
    have hUne : ⟪projP (L.e p) (L.e u), projP (L.e p) (L.e u)⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, hU]; positivity
    have hgs := norm_sq_gs (projP (L.e p) (L.e u)) (projP (L.e p) (L.e v)) hUne
    rw [hU, hV, hUV] at hgs
    have hcov := qvG_mul_qvG_sub_sq (G := G) p u v
    rw [hdd] at hcov
    -- ‖π_U V‖² = det Gi / (sG A)
    have hY : ‖projP (projP (L.e p) (L.e u)) (projP (L.e p) (L.e v))‖ ^ 2
        = ((detGi G : Int) : ℝ) / ((sG : ℝ) * ((qvG G p u : Int) : ℝ)) := by
      have hs0 : (0 : ℝ) < sG := by exact_mod_cast hsG
      have hcovR : ((qvG G p u : Int) : ℝ) * ((qvG G p v : Int) : ℝ)
          - ((bvG G p u v : Int) : ℝ) * ((bvG G p u v : Int) : ℝ)
          = ((dotG G p p : Int) : ℝ) * 1 * ((detGi G : Int) : ℝ) := by exact_mod_cast hcov
      push_cast at hgs hP ⊢
      rw [eq_div_iff (by positivity)]
      field_simp at hgs
      nlinarith [hgs, hcovR, hAR, hs0]
    rw [hU, hY]
    have hppR : (0 : ℝ) < ((dotG G p p : Int) : ℝ) := by exact_mod_cast hpp
    have hs0 : (0 : ℝ) < sG := by exact_mod_cast hsG
    have hdetR : (0 : ℝ) < ((detGi G : Int) : ℝ) := by exact_mod_cast hdet
    have hrdR : (0 : ℝ) < rd := by exact_mod_cast hrd
    have hhermR : 3 * (((qvG G p u : Int) : ℝ) * ((qvG G p u : Int) : ℝ))
        ≤ 4 * ((dotG G p p : Int) : ℝ) * ((detGi G : Int) : ℝ) := by exact_mod_cast hherm
    have hbigR : 7 * (rd : ℝ) * rd * ((detGi G : Int) : ℝ) < 12 * (sG : ℝ) * rn * rn * ((qvG G p u : Int) : ℝ) := by
      exact_mod_cast hbig
    push_cast
    rw [div_pow, div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
    -- A/(pp sG) + det/(sG A) ≤ (7/3) det/(sG A) < 4 rn²/rd²
    have hA2 : ((qvG G p u : Int) : ℝ) * ((qvG G p u : Int) : ℝ) ≤ (4/3) * ((dotG G p p : Int) : ℝ) * ((detGi G : Int) : ℝ) := by
      linarith
    field_simp
    nlinarith [hA2, hbigR, hAR, hppR, hs0, hdetR, hrdR, mul_pos hAR hppR]
  · right
    refine ⟨cross u p, ?_, ?_, ?_⟩
    · intro h0
      have : qvG G p u = madj G (cross u p) := qvG_eq_madj_cross p u
      rw [h0] at this
      simp [madj] at this
      omega
    · simp only [dot, cross]; ring
    · rw [← qvG_eq_madj_cross]; push Not at hbig; linarith

end
end Horizon
