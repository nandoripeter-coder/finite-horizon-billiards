/-
  Layer 3 for a general lattice: from a passing `checkDirG` to lines of `ℝ³`.  The scatterers are the balls of
  radius `rn/rd` (Euclidean, in physical space) around `B (D⁻¹ c) + B N`, `N ∈ ℤ³`, where `B` has columns
  `b₁, b₂, b₃` with Gram matrix `G` (`LatBasis`).  A certified direction is `B p`.  Same proof as
  `Geometry.lean`; the only new facts are `dete (B a) (B b) (B c) = det3 a b c · det B` and `det B ≠ 0`.
-/
import Horizon.CoverG
import Horizon.Span
import Horizon.Geometry

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

/-- The scatterers on `ℝ³ / B ℤ³`. -/
def ConfigG (D : Int) (balls : List Ball) : Set (E × ℝ) :=
  {b | ∃ bl ∈ balls, ∃ N : V3, b = (L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N, (bl.rn : ℝ) / bl.rd)}

lemma LatBasis.e_apply (a : V3) (i : Fin 3) :
    L.e a i = (a.x : ℝ) * L.b1 i + (a.y : ℝ) * L.b2 i + (a.z : ℝ) * L.b3 i := by
  simp [LatBasis.e]

lemma LatBasis.e_add (a b : V3) : L.e (V3.add a b) = L.e a + L.e b := by
  ext i; simp only [LatBasis.e_apply, V3.add, PiLp.add_apply]; push_cast; ring

lemma LatBasis.e_zsmul (n : Int) (a : V3) : L.e (V3.zsmul n a) = (n : ℝ) • L.e a := by
  ext i; simp only [LatBasis.e_apply, V3.zsmul, PiLp.smul_apply, smul_eq_mul]; push_cast; ring

lemma LatBasis.ofE_smul_toE (t : ℝ) (c : V3) : L.ofE (t • c.toE) = t • L.e c := by
  ext i; simp [LatBasis.ofE, LatBasis.e, V3.toE]; ring

/-- `det (B a, B b, B c) = det3 a b c · det B`. -/
lemma LatBasis.dete_e (a b c : V3) :
    dete (L.e a) (L.e b) (L.e c) = ((det3 a b c : Int) : ℝ) * dete L.b1 L.b2 L.b3 := by
  simp only [dete, LatBasis.e_apply, det3]; push_cast; ring

/-- `det B² = det (Gram)`, so `det B ≠ 0` as soon as `det Gi ≠ 0`. -/
lemma LatBasis.dete_sq (L : LatBasis G sG) :
    dete L.b1 L.b2 L.b3 ^ 2 =
      ⟪L.b1, L.b1⟫ * (⟪L.b2, L.b2⟫ * ⟪L.b3, L.b3⟫ - ⟪L.b2, L.b3⟫ * ⟪L.b2, L.b3⟫)
      - ⟪L.b1, L.b2⟫ * (⟪L.b1, L.b2⟫ * ⟪L.b3, L.b3⟫ - ⟪L.b2, L.b3⟫ * ⟪L.b1, L.b3⟫)
      + ⟪L.b1, L.b3⟫ * (⟪L.b1, L.b2⟫ * ⟪L.b2, L.b3⟫ - ⟪L.b2, L.b2⟫ * ⟪L.b1, L.b3⟫) := by
  simp only [dete, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The integer determinant of `Gi`. -/
def detGi (G : Sym3) : Int :=
  G.a11 * (G.a22 * G.a33 - G.a23 * G.a23) - G.a12 * (G.a12 * G.a33 - G.a23 * G.a13)
    + G.a13 * (G.a12 * G.a23 - G.a22 * G.a13)

lemma LatBasis.dete_ne_zero (L : LatBasis G sG) (hsG : 0 < sG) (hdet : detGi G ≠ 0) :
    dete L.b1 L.b2 L.b3 ≠ 0 := by
  intro h0
  have hsq := L.dete_sq
  rw [h0, L.h11, L.h12, L.h13, L.h22, L.h23, L.h33] at hsq
  have hs0 : (sG : ℝ) ≠ 0 := by exact_mod_cast hsG.ne'
  have : ((detGi G : Int) : ℝ) = 0 := by
    have h3 : ((detGi G : Int) : ℝ) / ((sG : ℝ) * sG * sG) = 0 := by
      rw [show ((detGi G : Int) : ℝ) / ((sG : ℝ) * sG * sG) = (0 : ℝ) ^ 2 by
        rw [hsq]; simp only [detGi]; push_cast; field_simp; try ring]
      norm_num
    rcases div_eq_zero_iff.mp h3 with h | h
    · exact h
    · exfalso; exact (mul_ne_zero (mul_ne_zero hs0 hs0) hs0) h
  exact hdet (by exact_mod_cast this)

/-- A passing `checkDirG` carries `det (p,u,v) = ±1`. -/
lemma det3_of_checkDirG {D : Int} {balls : List Ball} {d : Dir}
    (h : checkDirG G sG D balls d = true) :
    det3 d.p d.u d.v = 1 ∨ det3 d.p d.u d.v = -1 := by
  rw [checkDirG] at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    omega

/-- A certified direction has `pᵀ G p > 0` (its image `B p` is not zero). -/
lemma dotG_pos_of_det (hsG : 0 < sG) (hdB : dete L.b1 L.b2 L.b3 ≠ 0) {p u v : V3}
    (hs : det3 p u v = 1 ∨ det3 p u v = -1) : 0 < dotG G p p := by
  have hne : L.e p ≠ 0 := by
    intro h0
    have := L.dete_e p u v
    have hz : dete (0 : E) (L.e u) (L.e v) = 0 := by simp [dete]
    rw [h0, hz] at this
    rcases hs with h | h <;> rw [h] at this <;> push_cast at this
    · exact hdB (by linear_combination (-1 : ℝ) * this)
    · exact hdB (by linear_combination this)
  have hpos : 0 < ⟪L.e p, L.e p⟫ := real_inner_self_pos.mpr hne
  rw [L.inner_e] at hpos
  have hs0 : (0 : ℝ) < sG := by exact_mod_cast hsG
  have : (0 : ℝ) < ((dotG G p p : Int) : ℝ) := by
    have := (div_pos_iff.mp hpos)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.mpr hs0.le)
  exact_mod_cast this

/-- A covering site is the projection of a real centre plus a lattice vector. -/
lemma site_eqG (hdB : dete L.b1 L.b2 L.b3 ≠ 0) (p u v c : V3) (D : Int) (hD : 0 < D)
    (hs : det3 p u v = 1 ∨ det3 p u v = -1) (hp : ⟪L.e p, L.e p⟫ ≠ 0) (j k : Int) :
    ∃ N : V3,
      siteG L p u v D (siteCoords (det3 p u v) p u v c) j k
        = projP (L.e p) (L.ofE (((D : ℝ))⁻¹ • c.toE) + L.e N) := by
  have hD0 : ((D : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hD)
  have hsne : ((det3 p u v : Int) : ℝ) ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hdne : dete (L.e p) (L.e u) (L.e v) ≠ 0 := by rw [L.dete_e]; exact mul_ne_zero hsne hdB
  obtain ⟨m1, hm1⟩ := modD_sub_dvd (siteCoords (det3 p u v) p u v c).1 D
  obtain ⟨m2, hm2⟩ := modD_sub_dvd (siteCoords (det3 p u v) p u v c).2 D
  refine ⟨V3.add (V3.zsmul (j - m1) u) (V3.zsmul (k - m2) v), ?_⟩
  rw [L.ofE_smul_toE, projP_add, projP_smul, projP_mem_span hdne hp, L.e_add, L.e_zsmul, L.e_zsmul,
    projP_add, projP_smul, projP_smul]
  simp only [siteG, ptG, pt', dete_smul_mid, dete_smul_last, L.dete_e]
  rw [hm1, hm2]
  simp only [siteCoords, det3_cyc c v p, det3_cyc u c p]
  have hdB' := hdB
  match_scalars <;>
    (rcases hs with h | h <;> rw [h] <;> push_cast <;> field_simp <;> ring)

/-- **Every line of a certified direction meets a ball**, in physical space. -/
theorem line_blockedG (hsG : 0 < sG) (hdB : dete L.b1 L.b2 L.b3 ≠ 0) {D : Int} (hD : 0 < D)
    {balls : List Ball} (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) {d : Dir}
    (h : checkDirG G sG D balls d = true) (q : E) :
    ∃ bl ∈ balls, ∃ (N : V3) (t : ℝ),
      dist (q + t • L.e d.p) (L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N) < (bl.rn : ℝ) / bl.rd := by
  have hs := det3_of_checkDirG h
  have hpp : 0 < dotG G d.p d.p := dotG_pos_of_det L hsG hdB hs
  have hs0 : (sG : ℝ) ≠ 0 := by exact_mod_cast hsG.ne'
  have hp : ⟪L.e d.p, L.e d.p⟫ ≠ 0 := by
    rw [L.inner_e]; exact div_ne_zero (by exact_mod_cast hpp.ne') hs0
  have hsne : ((det3 d.p d.u d.v : Int) : ℝ) ≠ 0 := by rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
  have hdne : dete (L.e d.p) (L.e d.u) (L.e d.v) ≠ 0 := by rw [L.dete_e]; exact mul_ne_zero hsne hdB
  set x := dete (L.e d.p) q (L.e d.v) / dete (L.e d.p) (L.e d.u) (L.e d.v) with hxdef
  set y := dete (L.e d.p) (L.e d.u) q / dete (L.e d.p) (L.e d.u) (L.e d.v) with hydef
  have hq : projP (L.e d.p) q = ptG L d.p d.u d.v x y := by
    rw [projP_mem_span hdne hp q]; rfl
  obtain ⟨i, bl, sc, j, k, h1, h2, h3⟩ := checkDirG_sound L hsG hD balls hpos d hpp h x y
  have hmem : bl ∈ balls := List.mem_of_getElem? h1
  have hsc : sc = siteCoords (det3 d.p d.u d.v) d.p d.u d.v bl.c := by
    rw [List.getElem?_map, h1, Option.map_some] at h2
    exact (Option.some_inj.mp h2).symm
  obtain ⟨N, hN⟩ := site_eqG L hdB d.p d.u d.v bl.c D hD hs hp j k
  refine ⟨bl, hmem, N, (line_meets_ball_iff hp q _ _).2 ?_⟩
  rw [projP_sub, hq, ← hN, ← hsc]
  exact h3

theorem no_free_lineG (hsG : 0 < sG) (hdB : dete L.b1 L.b2 L.b3 ≠ 0) {D : Int} (hD : 0 < D)
    {balls : List Ball} (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) {d : Dir}
    (h : checkDirG G sG D balls d = true) (q : E) :
    ¬ FreeLine (ConfigG L D balls) q (L.e d.p) := by
  intro hfree
  obtain ⟨bl, hmem, N, t, ht⟩ := line_blockedG L hsG hdB hD hpos h q
  exact hfree _ ⟨bl, hmem, N, rfl⟩ t ht

end
end Horizon
