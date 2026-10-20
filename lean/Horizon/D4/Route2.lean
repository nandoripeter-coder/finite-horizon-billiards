/-
  d = 4, Stage C3 route 2: directions inside a rational plane `H = span(a, b)`.

  Suppose one direction `p₀ ∈ H` is blocked by the configuration with every radius shrunk by `δ`
  (a certificate on the shrunk ball list `S'`).  Then every translate `q + H` passes within `r - δ` of a
  centre.  For a direction `P = α a + β b` (`α, β` coprime, `jα - iβ = 1`) the centre's translates by
  multiples of `λ = i a + j b` project, along `P`, onto a 1-D lattice in `H ∩ P^⊥` of spacing
  `|π_{P^⊥} λ| = sqrt(Gram(a,b)) / |P|`.  Pythagoras: the line `q + ℝP` passes within
  `sqrt((r - δ)² + Gram(a,b) / (4 |P|²))` of a centre, which is `< r` once `|P|²` is large.
-/

import Horizon.D4.Route1

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace
open Submodule Module Horizon.D4.Flag

/-- Integer translates of configuration points are configuration points. -/
lemma config_translate {D : Int} {S : List Ball} {x : E × ℝ} (hx : x ∈ Config D S) (m : V4) :
    (x.1 + m.toE, x.2) ∈ Config D S := by
  obtain ⟨b, hb, n, rfl⟩ := hx
  exact ⟨b, hb, n.add m, by simp [cen_add]⟩

lemma zvec_toE (m : Fin 4 → ℤ) : zvec m = (V4.mk (m 0) (m 1) (m 2) (m 3)).toE := zvec_eq_toE m

/-- **Route 2.** -/
theorem route2_blocks {D : Int} {S S' : List Ball} {δ r0 : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r0)
    (hsh : ∀ x ∈ Config D S', ∃ y ∈ Config D S, y.1 = x.1 ∧ y.2 = x.2 + δ)
    (hrad : ∀ x ∈ Config D S', r0 ≤ x.2)
    {a b : Fin 4 → ℤ} {p0 : E} (hp0H : p0 ∈ span ℝ ({zvec a, zvec b} : Set E))
    (hp0 : ∀ q : E, ∃ x ∈ Config D S', ∃ t : ℝ, dist (q + t • p0) x.1 < x.2)
    {P : Fin 4 → ℤ} {α β i j : ℤ} (hP : zvec P = (α : ℝ) • zvec a + (β : ℝ) • zvec b)
    (hP0 : P ≠ 0) (hij : j * α - i * β = 1)
    (hcap : ((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) / (4 * ‖zvec P‖ ^ 2)
      ≤ 2 * r0 * δ + δ ^ 2) (q : E) :
    ∃ x ∈ Config D S, ∃ t : ℝ, dist (q + t • zvec P) x.1 < x.2 := by
  set A := zvec a
  set Bv := zvec b
  set Pv := zvec P
  set H := span ℝ ({A, Bv} : Set E)
  have hPv0 : Pv ≠ 0 := by
    intro h; apply hP0; funext k
    have := congrArg (fun x : E => x k) h; simpa [Pv, zvec] using this
  have hPpos : 0 < ‖Pv‖ ^ 2 := by have := norm_pos_iff.2 hPv0; positivity
  -- λ = i a + j b and its projection d
  set lam : Fin 4 → ℤ := fun k => i * a k + j * b k
  have hlam : zvec lam = (i : ℝ) • A + (j : ℝ) • Bv := by ext k; simp [lam, A, Bv, zvec]
  set d := perpL Pv (zvec lam)
  -- |d|² = Gram(a,b) / |P|²
  have hd2 : ‖d‖ ^ 2 = ((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) / ‖Pv‖ ^ 2 := by
    rw [norm_perpL_sq Pv _ hPv0]
    have hgram : ‖zvec lam‖ ^ 2 * ‖Pv‖ ^ 2 - ⟪zvec lam, Pv⟫ ^ 2 =
        ((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) := by
      have e1 : ‖zvec lam‖ ^ 2 = (i : ℝ) ^ 2 * ‖A‖ ^ 2 + 2 * i * j * ⟪A, Bv⟫ + (j : ℝ) ^ 2 * ‖Bv‖ ^ 2 := by
        rw [hlam, @norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
        simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]; ring
      have e2 : ‖Pv‖ ^ 2 = (α : ℝ) ^ 2 * ‖A‖ ^ 2 + 2 * α * β * ⟪A, Bv⟫ + (β : ℝ) ^ 2 * ‖Bv‖ ^ 2 := by
        rw [hP, @norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
        simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]; ring
      have e3 : ⟪zvec lam, Pv⟫ = (i : ℝ) * α * ‖A‖ ^ 2 + ((i : ℝ) * β + j * α) * ⟪A, Bv⟫
          + (j : ℝ) * β * ‖Bv‖ ^ 2 := by
        rw [hlam, hP]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm A Bv]
        ring
      have hA : ‖A‖ ^ 2 = ((∑ k, a k * a k : ℤ) : ℝ) := norm_zvec_sq a
      have hB : ‖Bv‖ ^ 2 = ((∑ k, b k * b k : ℤ) : ℝ) := norm_zvec_sq b
      have hAB : ⟪A, Bv⟫ = ((∑ k, a k * b k : ℤ) : ℝ) := inner_zvec a b
      have hij' : (j : ℝ) * α - i * β = 1 := by exact_mod_cast hij
      rw [e1, e2, e3, hA, hB, hAB]
      push_cast
      have : ((j : ℝ) * α - i * β) ^ 2 = 1 := by rw [hij']; norm_num
      linear_combination (((∑ k, (a k : ℝ) * a k) * (∑ k, (b k : ℝ) * b k) -
        (∑ k, (a k : ℝ) * b k) ^ 2)) * this
    rw [← hgram]; field_simp
  -- the plane certificate: a centre within r' of the plane translate
  obtain ⟨x', hx'S, t0, ht0⟩ := hp0 q
  obtain ⟨y, hyS, hy1, hy2⟩ := hsh x' hx'S
  have hr' := hrad x' hx'S
  set c := x'.1
  -- decompose c - q = h + e, h ∈ H, e ∈ Hᗮ
  obtain ⟨h, hh, e, he, hce⟩ := H.exists_add_mem_mem_orthogonal (c - q)
  have he_le : ‖e‖ < x'.2 := by
    have hp0' : t0 • p0 ∈ H := H.smul_mem _ hp0H
    have hsub : h - t0 • p0 ∈ H := H.sub_mem hh hp0'
    have horth : ⟪h - t0 • p0, e⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hsub he
    have : ‖c - (q + t0 • p0)‖ ^ 2 = ‖h - t0 • p0‖ ^ 2 + ‖e‖ ^ 2 := by
      have : c - (q + t0 • p0) = (h - t0 • p0) + e := by rw [← sub_sub, hce]; abel
      rw [this, @norm_add_sq_real, horth]; ring
    have h2 : ‖e‖ ^ 2 ≤ ‖c - (q + t0 • p0)‖ ^ 2 := by rw [this]; nlinarith [sq_nonneg ‖h - t0 • p0‖]
    rw [dist_comm, dist_eq_norm] at ht0
    have h3 : ‖e‖ ≤ ‖c - (q + t0 • p0)‖ := by
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2
    linarith
  -- h = μ λ + ν P
  obtain ⟨xa, xb, hxab⟩ := (Submodule.mem_span_pair).1 hh
  set μ : ℝ := xb * α - xa * β
  set ν : ℝ := xa * j - xb * i
  have hhμ : h = μ • zvec lam + ν • Pv := by
    rw [← hxab, hlam, hP]
    have hij' : (j : ℝ) * α - i * β = 1 := by exact_mod_cast hij
    simp only [μ, ν, smul_add, smul_smul, add_smul]
    have hA : A = ((j : ℝ) * α - i * β) • A := by rw [hij', one_smul]
    have hB : Bv = ((j : ℝ) * α - i * β) • Bv := by rw [hij', one_smul]
    conv_lhs => rw [hA, hB]
    module
  set k := round μ
  refine ⟨(y.1 + (V4.mk (-(k * lam 0)) (-(k * lam 1)) (-(k * lam 2)) (-(k * lam 3))).toE, y.2),
    config_translate hyS _, ⟪c - (k : ℝ) • zvec lam - q, Pv⟫ / ‖Pv‖ ^ 2, ?_⟩
  have hshift : (V4.mk (-(k * lam 0)) (-(k * lam 1)) (-(k * lam 2)) (-(k * lam 3))).toE =
      -((k : ℝ) • zvec lam) := by
    ext l; fin_cases l <;> simp [V4.toE, zvec, lam]
  simp only
  rw [hshift, hy1, hy2, dist_eq_norm]
  set c' := c + -((k : ℝ) • zvec lam)
  have e1 : q + (⟪c - (k : ℝ) • zvec lam - q, Pv⟫ / ‖Pv‖ ^ 2) • Pv - c' =
      -(perpL Pv (c' - q)) := by
    rw [perpL_apply]; simp only [c', ← sub_eq_add_neg]; abel
  have hePv : ⟪e, Pv⟫ = 0 := by
    have hPH : Pv ∈ H := by
      rw [hP]; exact H.add_mem (H.smul_mem _ (subset_span (by simp)))
        (H.smul_mem _ (subset_span (by simp)))
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hPH he
  have e2 : perpL Pv (c' - q) = (μ - k) • d + e := by
    have : c' - q = (μ - k) • zvec lam + ν • Pv + e := by
      simp only [c']; rw [show c + -((k : ℝ) • zvec lam) - q = (c - q) - (k : ℝ) • zvec lam by abel,
        hce, hhμ]; module
    rw [this, map_add, map_add, map_smul, map_smul, perpL_of_orth hePv]
    have : perpL Pv Pv = 0 := by
      rw [perpL_apply, real_inner_self_eq_norm_sq, div_self hPpos.ne', one_smul, sub_self]
    rw [this, smul_zero, add_zero]
  rw [e1, norm_neg, e2]
  have hdH : ⟪d, e⟫ = 0 := by
    have hdH : d ∈ H := by
      simp only [d]; rw [perpL_apply, hlam, hP]
      refine H.sub_mem (H.add_mem (H.smul_mem _ (subset_span (by simp)))
        (H.smul_mem _ (subset_span (by simp)))) (H.smul_mem _ (H.add_mem
        (H.smul_mem _ (subset_span (by simp))) (H.smul_mem _ (subset_span (by simp)))))
    exact Submodule.inner_right_of_mem_orthogonal hdH he
  have hsq : ‖(μ - k) • d + e‖ ^ 2 = (μ - k) ^ 2 * ‖d‖ ^ 2 + ‖e‖ ^ 2 := by
    rw [@norm_add_sq_real, real_inner_smul_left, hdH, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hround : (μ - k) ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round μ
    rw [← sq_abs]; nlinarith [abs_nonneg (μ - k)]
  have hd2' : (μ - k) ^ 2 * ‖d‖ ^ 2 ≤ 2 * r0 * δ + δ ^ 2 := by
    rw [hd2]
    have hG : (0 : ℝ) ≤ ((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) / ‖Pv‖ ^ 2 := by
      rw [← hd2]; positivity
    calc (μ - k) ^ 2 * (((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) / ‖Pv‖ ^ 2)
        ≤ 1 / 4 * (((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) / ‖Pv‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hround hG
      _ = ((∑ k, a k * a k) * (∑ k, b k * b k) - (∑ k, a k * b k) ^ 2 : ℤ) / (4 * ‖Pv‖ ^ 2) := by
          field_simp
      _ ≤ 2 * r0 * δ + δ ^ 2 := hcap
  have hlt : ‖(μ - k) • d + e‖ ^ 2 < (x'.2 + δ) ^ 2 := by
    rw [hsq]
    have hx2 : 0 ≤ x'.2 := hr0.trans hr'
    have : ‖e‖ ^ 2 < x'.2 ^ 2 := by
      exact pow_lt_pow_left₀ he_le (norm_nonneg _) two_ne_zero
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hr0.trans hr']) hlt

end

end Horizon.D4
