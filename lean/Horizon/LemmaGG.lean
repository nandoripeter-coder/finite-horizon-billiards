/-
  The rational branch outside the index set, part 2 (general lattice): **Lemma 4.2 / Lemma G as a blocking
  statement.**  `p` primitive, `m` a primitive integer normal with `m · p = 0`, `n = dualN m`.  If the heights of
  the centres along `n` are `α`-dense and `α² det Gi / (sG madj m) + madj m / (4 sG ppG) < r²`, every line of
  direction `Ψ p` meets a ball.

  Fibration: `c` with `c·p = 1` (Bezout), `x = c × m` has `x·m = 0` and `x × p = m`; `X = π_{Ψp}(Ψx)` is orthogonal
  to `n`, `‖X‖² = qvG p x / (ppG sG) = madj m / (ppG sG)`.  A projected point splits orthogonally into its
  height part (`≤ α/‖n‖` after choosing the ball) and its part along `X` (`≤ ‖X‖/2` after rounding).
-/
import Horizon.ShortG

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

/-- `det(a,b,c)²` is the Gram determinant (any three vectors of `E`). -/
lemma dete_sq_gen (a b c : E) :
    dete a b c ^ 2 =
      ⟪a, a⟫ * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ * ⟪b, c⟫)
      - ⟪a, b⟫ * (⟪a, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ * ⟪a, c⟫)
      + ⟪a, c⟫ * (⟪a, b⟫ * ⟪b, c⟫ - ⟪b, b⟫ * ⟪a, c⟫) := by
  simp only [dete, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- A vector orthogonal to three pairwise orthogonal nonzero vectors is zero. -/
lemma eq_zero_of_perp3 {a b c z : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (hza : ⟪z, a⟫ = 0) (hzb : ⟪z, b⟫ = 0) (hzc : ⟪z, c⟫ = 0) : z = 0 := by
  have hd : dete a b c ≠ 0 := by
    intro h0
    have := dete_sq_gen a b c
    rw [h0, hab, hac, hbc] at this
    have ha2 : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr ha
    have hb2 : 0 < ⟪b, b⟫ := real_inner_self_pos.mpr hb
    have hc2 : 0 < ⟪c, c⟫ := real_inner_self_pos.mpr hc
    nlinarith [mul_pos (mul_pos ha2 hb2) hc2]
  have hz := cramer hd z
  have hzz : ⟪z, z⟫ = 0 := by
    nth_rewrite 2 [hz]
    simp only [inner_add_right, real_inner_smul_right, hza, hzb, hzc, mul_zero, add_zero]
  exact inner_self_eq_zero.mp hzz

lemma cross_cross_eq (c m p : V3) (hcp : dot c p = 1) (hmp : dot m p = 0) : cross (cross c m) p = m := by
  obtain ⟨cx, cy, cz⟩ := c; obtain ⟨mx, my, mz⟩ := m; obtain ⟨px, py, pz⟩ := p
  simp only [dot] at hcp hmp
  simp only [cross, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination mx * hcp - cx * hmp
  · linear_combination my * hcp - cy * hmp
  · linear_combination mz * hcp - cz * hmp

set_option maxHeartbeats 2000000 in
/-- **Lemma G, general lattice, as a blocking statement.** -/
theorem line_meets_of_lemmaGG (hsG : 0 < sG) (hdet : 0 < detGi G) {D : Int} {balls : List Ball}
    {rr : ℝ} (hrad : ∀ b ∈ balls, (b.rn : ℝ) / b.rd = rr) (hrr : 0 < rr)
    {p m : V3} (hpprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) (hpp : 0 < dotG G p p)
    (hm0 : m ≠ ⟨0, 0, 0⟩) (hperp : dot m p = 0)
    (α : ℝ) (hdens : ∀ s : ℝ, ∃ bl ∈ balls, ∃ N₀ : V3,
      |s - ⟪L.dualN m, L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫| ≤ α)
    (hbudget : α ^ 2 * (detGi G : ℝ) / ((sG : ℝ) * madj G m)
        + (madj G m : ℝ) / (4 * ((sG : ℝ) * dotG G p p)) < rr ^ 2)
    (q : E) :
    ∃ b ∈ ConfigG L D balls, ∃ t : ℝ, dist (q + t • L.e p) b.1 < b.2 := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  have hs0 : (0 : ℝ) < sG := by exact_mod_cast hsG
  have hdetR : (0 : ℝ) < detGi G := by exact_mod_cast hdet
  have hppR : (0 : ℝ) < dotG G p p := by exact_mod_cast hpp
  set w : E := L.e p with hwdef
  have hww : ⟪w, w⟫ ≠ 0 := by rw [hwdef, L.inner_e]; positivity
  have hw0 : w ≠ 0 := fun h => hww (by rw [h, inner_zero_left])
  set n : E := L.dualN m with hndef
  have hn0 : n ≠ 0 := L.dualN_ne_zero hdB hm0
  have hn2 := L.norm_dualN_sq hsG hdet.ne' m
  have hnpos : 0 < ‖n‖ ^ 2 := by have := norm_pos_iff.2 hn0; positivity
  have hmadj : (0 : ℝ) < (madj G m : ℝ) := by
    rw [hn2] at hnpos
    rcases (div_pos_iff.mp hnpos) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact pos_of_mul_pos_right h1 hs0.le
    · exact absurd h2 (not_lt.mpr hdetR.le)
  -- n ⊥ w
  have hnw : ⟪n, w⟫ = 0 := by
    rw [hwdef, ← L.ofE_toE p, L.inner_dualN hdB]
    simp only [V3.toE]; simp
    have : (m.x : ℝ) * p.x + (m.y : ℝ) * p.y + (m.z : ℝ) * p.z = ((dot m p : Int) : ℝ) := by
      simp only [dot]; push_cast; ring
    linarith [this, show ((dot m p : Int) : ℝ) = 0 by exact_mod_cast hperp]
  -- the fibre vector
  obtain ⟨c, hc⟩ := exists_dot_eq p hpprim 1
  set x : V3 := cross c m with hxdef
  have hxp : cross x p = m := cross_cross_eq c m p hc hperp
  have hxm : dot m x = 0 := by simp only [hxdef, dot, cross]; ring
  set X : E := projP w (L.e x) with hXdef
  have hX2 : ‖X‖ ^ 2 = (madj G m : ℝ) / ((sG : ℝ) * dotG G p p) := by
    obtain ⟨hU, -, -⟩ := plane_grams L hsG hpp x x
    rw [hXdef, hwdef, hU, qvG_eq_madj_cross, hxp]; push_cast; ring
  have hX0 : X ≠ 0 := by
    intro h0; have := hX2; rw [h0, norm_zero] at this
    have : (0 : ℝ) < (madj G m : ℝ) / ((sG : ℝ) * dotG G p p) := by positivity
    linarith
  have hnX : ⟪n, X⟫ = 0 := by
    rw [hXdef, real_inner_comm, inner_projP_right hnw, real_inner_comm, ← L.ofE_toE x, L.inner_dualN hdB]
    simp only [V3.toE]; simp
    have : (m.x : ℝ) * x.x + (m.y : ℝ) * x.y + (m.z : ℝ) * x.z = ((dot m x : Int) : ℝ) := by
      simp only [dot]; push_cast; ring
    linarith [this, show ((dot m x : Int) : ℝ) = 0 by exact_mod_cast hxm]
  have hwX : ⟪w, X⟫ = 0 := by rw [hXdef]; exact inner_projP_left w _
  have hXw : ⟪X, w⟫ = 0 := by rw [real_inner_comm]; exact hwX
  have hXn : ⟪X, n⟫ = 0 := by rw [real_inner_comm]; exact hnX
  -- choose the ball by the height
  obtain ⟨bl, hbl, N₀, hle⟩ := hdens ⟪n, q⟫
  set z₀ : E := L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀ with hz₀
  set y : E := projP w (q - z₀) with hydef
  set h : ℝ := ⟪n, y⟫ with hhdef
  have hh : h = ⟪n, q⟫ - ⟪n, z₀⟫ := by
    rw [hhdef, hydef, real_inner_comm, inner_projP_right hnw, real_inner_comm, inner_sub_right]
  have hhα : |h| ≤ α := by rw [hh]; exact hle
  set y₁ : E := y - (h / ‖n‖ ^ 2) • n with hy₁
  have hy₁n : ⟪y₁, n⟫ = 0 := by
    rw [hy₁, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm, ← hhdef]
    field_simp; ring
  have hyw : ⟪y, w⟫ = 0 := by rw [hydef, real_inner_comm]; exact inner_projP_left w _
  have hy₁w : ⟪y₁, w⟫ = 0 := by
    rw [hy₁, inner_sub_left, real_inner_smul_left, hnw, hyw]; ring
  set lam : ℝ := ⟪y₁, X⟫ / ‖X‖ ^ 2 with hlam
  have hX2pos : 0 < ‖X‖ ^ 2 := by have := norm_pos_iff.2 hX0; positivity
  have hy₁X : y₁ = lam • X := by
    have hz := eq_zero_of_perp3 (a := w) (b := n) (c := X) (z := y₁ - lam • X) hw0 hn0 hX0
      (by rw [real_inner_comm]; exact hnw) hwX hnX
      (by rw [inner_sub_left, real_inner_smul_left, hXw, hy₁w]; ring)
      (by rw [inner_sub_left, real_inner_smul_left, hXn, hy₁n]; ring)
      (by rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hlam]; field_simp; ring)
    exact sub_eq_zero.mp hz
  -- round along X
  set k : ℤ := round lam with hk
  set N : V3 := V3.add N₀ (V3.zsmul k x) with hN
  have hrad_bl := hrad bl hbl
  refine ⟨(L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N, (bl.rn : ℝ) / bl.rd), ⟨bl, hbl, N, rfl⟩, ?_⟩
  refine (line_meets_ball_iff hww q _ _).2 ?_
  have hsplit : projP w (q - (L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N))
      = (h / ‖n‖ ^ 2) • n + (lam - k) • X := by
    have hcen : L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N = z₀ + (k : ℝ) • L.e x := by
      rw [hN, L.e_add, L.e_zsmul, hz₀]; abel
    rw [hcen, show q - (z₀ + (k : ℝ) • L.e x) = (q - z₀) - (k : ℝ) • L.e x by abel, projP_sub, projP_smul,
      ← hydef, ← hXdef]
    have : y = (h / ‖n‖ ^ 2) • n + y₁ := by rw [hy₁]; abel
    rw [this, hy₁X]; module
  rw [hsplit, hrad_bl]
  have hperpnX : ⟪(h / ‖n‖ ^ 2) • n, (lam - k) • X⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hnX]; ring
  have hnorm : ‖(h / ‖n‖ ^ 2) • n + (lam - k) • X‖ ^ 2
      = h ^ 2 / ‖n‖ ^ 2 + (lam - k) ^ 2 * ‖X‖ ^ 2 := by
    rw [norm_add_sq_real, hperpnX, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    field_simp; ring
  have hround : (lam - k) ^ 2 ≤ 1 / 4 := by
    have h1 := abs_sub_round lam
    rw [← hk] at h1
    calc (lam - k) ^ 2 = |lam - k| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 1 / 4 := by norm_num
  have hα0 : 0 ≤ α := le_trans (abs_nonneg _) hhα
  have hh2 : h ^ 2 ≤ α ^ 2 := by
    calc h ^ 2 = |h| ^ 2 := (sq_abs h).symm
      _ ≤ α ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hhα 2
  have hbound : h ^ 2 / ‖n‖ ^ 2 + (lam - k) ^ 2 * ‖X‖ ^ 2 < rr ^ 2 := by
    have e1 : h ^ 2 / ‖n‖ ^ 2 ≤ α ^ 2 * (detGi G : ℝ) / ((sG : ℝ) * madj G m) := by
      rw [hn2, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh2 hdetR.le) (by positivity)
    have e2 : (lam - k) ^ 2 * ‖X‖ ^ 2 ≤ (madj G m : ℝ) / (4 * ((sG : ℝ) * dotG G p p)) := by
      rw [hX2]
      have : (madj G m : ℝ) / (4 * ((sG : ℝ) * dotG G p p)) = (1 / 4) * ((madj G m : ℝ) / ((sG : ℝ) * dotG G p p)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hround (by positivity)
    linarith [hbudget]
  have hsq : ‖(h / ‖n‖ ^ 2) • n + (lam - k) • X‖ ^ 2 < rr ^ 2 := by rw [hnorm]; exact hbound
  exact lt_of_pow_lt_pow_left₀ 2 hrr.le hsq

end
end Horizon
