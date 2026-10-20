/-
  d = 4, Stage C0: the reduction `ReductionRest` follows from the rational case.

  * `line_meets_of_sub`: if every translate `q + V` of a subspace `V ⊆ lineSpan (hull v)` meets an open
    ball, so does every line of direction `v` (density of the line modulo ℤ⁴ in its hull).
  * Two independent integer normals and no third: the hull's line space is the plane
    `H = {m₁, m₂}^⊥`.  It contains the integer vectors `u₁ = cross m₁ m₂ e_s`, `u₂ = cross m₁ m₂ e_t`
    (independent for a suitable `s, t`), hence the pairwise non-parallel directions `u₁ + N u₂`; one of
    `N = 0, …, |dirs|` is parallel to no certified direction, and the rational case applies to it.
  * Three independent integer normals: `v` is a real multiple of an integer vector (`rational_of_three`).
-/

import Horizon.D4.Rational
import Horizon.D4.Route2
import Horizon.D4.Final2

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace
open Submodule Module Kronecker Horizon.Hull

/-- **Density.**  A subspace of the hull's line space whose translates all meet the configuration. -/
theorem line_meets_of_sub {D : Int} {B : List Ball} {v : E} {V : Submodule ℝ E}
    (hV : V ≤ lineSpan (hull v))
    (hcov : ∀ q : E, ∃ w ∈ V, ∃ x ∈ Config D B, dist (q + w) x.1 < x.2) (q : E) :
    ∃ x ∈ Config D B, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 := by
  obtain ⟨w, hwV, x, hx, hd⟩ := hcov q
  have hwH : w ∈ hull v := lineSpan_le _ (hV hwV)
  have hwcl : w ∈ closure ((lineGroup v : AddSubgroup E) : Set E) := by
    rw [← AddSubgroup.topologicalClosure_coe]; exact hwH
  obtain ⟨h, hh, hlt⟩ := Metric.mem_closure_iff.1 hwcl (x.2 - dist (q + w) x.1) (by linarith)
  obtain ⟨m, t, hm⟩ := hh
  have hheq : h = zvec m + t • v := by ext i; simpa using hm i
  set N : V4 := V4.mk (-(m 0)) (-(m 1)) (-(m 2)) (-(m 3))
  have hN : N.toE = -zvec m := by ext i; fin_cases i <;> simp [N, V4.toE, zvec]
  refine ⟨(x.1 + N.toE, x.2), config_translate hx N, t, ?_⟩
  rw [hN, dist_eq_norm]
  have : q + t • v - (x.1 + -zvec m) = (q + w - x.1) + (h - w) := by rw [hheq]; abel
  rw [this]
  calc ‖(q + w - x.1) + (h - w)‖ ≤ ‖q + w - x.1‖ + ‖h - w‖ := norm_add_le _ _
    _ < x.2 := by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm h w]; linarith

/-- Integer normals annihilate the hull's line space. -/
lemma lineSpan_perp {v : E} {n : Fin 4 → ℤ} (hperp : ⟪zvec n, v⟫ = 0) {u : E}
    (hu : u ∈ lineSpan (hull v)) : ⟪zvec n, u⟫ = 0 := by
  have hle : hull v ≤ intPairing (zvec n) := by
    refine AddSubgroup.topologicalClosure_minimal _ ?_ (isClosed_intPairing _)
    rintro x ⟨m, t, hx⟩
    obtain ⟨k, hk⟩ := inner_zvec_int n m
    refine ⟨k, ?_⟩
    have : x = zvec m + t • v := by ext i; simpa using hx i
    rw [this, inner_add_right, real_inner_smul_right, hperp, mul_zero, add_zero, hk]
  by_contra hne
  obtain ⟨k, hk⟩ := hle (hu ((2 * ⟪zvec n, u⟫)⁻¹))
  rw [real_inner_smul_right] at hk
  have h2 : (2 * ⟪zvec n, u⟫)⁻¹ * ⟪zvec n, u⟫ = 1 / 2 := by field_simp
  rw [h2] at hk
  have h2k : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith [hk]
    exact_mod_cast this
  omega

/-- Three independent integer normals among the dual family. -/
def ThreeNormals (v : E) : Prop :=
  ∃ m1 m2 m3 : Fin 4 → ℤ, ⟪zvec m1, v⟫ = 0 ∧ ⟪zvec m2, v⟫ = 0 ∧ ⟪zvec m3, v⟫ = 0 ∧
    LinearIndependent ℝ ![zvec m1, zvec m2, zvec m3]

/-- Without three independent integer normals the hull's line space has codimension ≤ 2. -/
theorem codim_le_two {v : E} (h3 : ¬ ThreeNormals v) :
    Module.finrank ℝ (lineSpan (hull v))ᗮ ≤ 2 := by
  obtain ⟨ι, hι, q, hind, hcard, hperp, hint⟩ := exists_dual_family (isClosed_hull v) (hull_span v)
  by_contra hlt
  push Not at hlt
  have h3c : 2 < Fintype.card ι := by rw [hcard]; exact hlt
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose m hm using fun k : Fin 3 => int_of_dual (hint (f k))
  apply h3
  refine ⟨m 0, m 1, m 2, ?_, ?_, ?_, ?_⟩
  · rw [← hm 0]; exact hperp _ v (v_mem_lineSpan v)
  · rw [← hm 1]; exact hperp _ v (v_mem_lineSpan v)
  · rw [← hm 2]; exact hperp _ v (v_mem_lineSpan v)
  · have := hind.comp f f.injective
    have heq : q ∘ f = ![zvec (m 0), zvec (m 1), zvec (m 2)] := by
      funext k; fin_cases k <;> simp [hm]
    rw [heq] at this; exact this

/-- `cross m1 m2 e_s` has a nonzero coordinate for some `s, t` when `m1, m2` are independent. -/
lemma exists_cross_ne {m1 m2 : Fin 4 → ℤ} (h : LinearIndependent ℝ ![zvec m1, zvec m2]) :
    ∃ s t : Fin 4, cross m1 m2 (Pi.single s 1) t ≠ 0 := by
  by_contra H
  push Not at H
  have e := fun s t => H s t
  have h00 := e 0 1; have h01 := e 0 2; have h02 := e 0 3; have h03 := e 1 2
  have h04 := e 1 3; have h05 := e 2 3; have h06 := e 1 0; have h07 := e 2 0
  have h08 := e 3 0; have h09 := e 2 1; have h10 := e 3 1; have h11 := e 3 2
  simp [cross, Pi.single_apply] at h00 h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11
  rw [LinearIndependent.pair_iff] at h
  by_cases hm : m1 = 0
  · have := h 1 0 (by simp [hm, zvec]; ext i; simp)
    norm_num at this
  · obtain ⟨k, hk⟩ : ∃ k, m1 k ≠ 0 := by
      by_contra hc; push Not at hc; exact hm (funext hc)
    have := h (m2 k) (-(m1 k)) (by
      ext l; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zvec_apply, PiLp.zero_apply]
      have : (m2 k * m1 l - m1 k * m2 l : ℤ) = 0 := by
        fin_cases k <;> fin_cases l <;> simp <;> linarith
      have : ((m2 k * m1 l - m1 k * m2 l : ℤ) : ℝ) = 0 := by exact_mod_cast this
      push_cast at this; linarith)
    exact hk (by exact_mod_cast neg_eq_zero.1 this.2)

lemma cross_orth1 (m1 m2 x : Fin 4 → ℤ) : ∑ i, cross m1 m2 x i * m1 i = 0 := by
  simp [cross, Fin.sum_univ_four]; ring
lemma cross_orth2 (m1 m2 x : Fin 4 → ℤ) : ∑ i, cross m1 m2 x i * m2 i = 0 := by
  simp [cross, Fin.sum_univ_four]; ring
lemma cross_self (m1 m2 : Fin 4 → ℤ) (t : Fin 4) : cross m1 m2 (Pi.single t 1) t = 0 := by
  fin_cases t <;> simp [cross, Pi.single_apply] <;> ring
lemma cross_anti (m1 m2 : Fin 4 → ℤ) (s t : Fin 4) :
    cross m1 m2 (Pi.single t 1) s = -cross m1 m2 (Pi.single s 1) t := by
  fin_cases s <;> fin_cases t <;> simp [cross, Pi.single_apply] <;> ring

/-- **Pigeonhole**: some `u₁ + N u₂`, `N ≤ |dirs|`, is parallel to no listed direction. -/
lemma exists_free_dir (dirs : List Dir) {u1 u2 : Fin 4 → ℤ} {s t : Fin 4}
    (h1t : u1 t ≠ 0) (h2t : u2 t = 0) (h2s : u2 s ≠ 0) :
    ∃ N : ℕ, ∀ d ∈ dirs, ∀ c : ℝ, zvec (u1 + (N : ℤ) • u2) ≠ c • d.p.toE := by
  by_contra H
  push Not at H
  choose g hg c hc using H
  -- `g` maps `Fin (L+1)` injectively into the indices of `dirs`
  have hst : s ≠ t := by rintro rfl; exact h2s h2t
  have key : ∀ N N' : ℕ, g N = g N' → N = N' := by
    intro N N' he
    have h1 := hc N; have h2 := hc N'
    rw [he] at h1
    have ct := congrArg (fun x : E => x t) h1; have ct' := congrArg (fun x : E => x t) h2
    have cs := congrArg (fun x : E => x s) h1; have cs' := congrArg (fun x : E => x s) h2
    simp [zvec, h2t] at ct ct' cs cs'
    have hdt : (g N').p.toE t ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ct'; exact h1t (by exact_mod_cast ct')
    have hcc : c N = c N' := by
      have : c N * (g N').p.toE t = c N' * (g N').p.toE t := by rw [← ct, ← ct']
      exact mul_right_cancel₀ hdt this
    rw [hcc] at cs
    have : ((N : ℤ) : ℝ) * u2 s = ((N' : ℤ) : ℝ) * u2 s := by
      have := cs.trans cs'.symm; push_cast at this ⊢; linarith
    have hu : (u2 s : ℝ) ≠ 0 := by exact_mod_cast h2s
    have := mul_right_cancel₀ hu this
    exact_mod_cast this
  -- injective map from `Fin (dirs.length + 1)` to `dirs`
  have hmem : ∀ N : ℕ, g N ∈ dirs := hg
  classical
  let F : Fin (dirs.length + 1) → Fin dirs.length := fun N =>
    ⟨dirs.idxOf (g N), List.idxOf_lt_length_of_mem (hmem N)⟩
  have hF : Function.Injective F := by
    intro a b hab
    simp only [F, Fin.mk.injEq] at hab
    have : g a = g b := by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem a)),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem b))]
      simp only [hab]
    exact Fin.ext (key a b this)
  have := Fintype.card_le_of_injective F hF
  simp at this

/-- **The reduction from the rational case.** -/
theorem reductionRest_of_rational {D : Int} {skel : List Ball} {dirs : List Dir}
    (hrat : ∀ P : Fin 4 → ℤ, P ≠ 0 → (∀ d ∈ dirs, ∀ c : ℝ, zvec P ≠ c • d.p.toE) →
      ∀ q : E, ∃ x ∈ Config D skel, ∃ t : ℝ, dist (q + t • zvec P) x.1 < x.2) :
    ReductionRest D skel dirs := by
  intro q v hv hr hnp
  by_cases h3 : ThreeNormals v
  · obtain ⟨m1, m2, m3, h1, h2, h3', hind⟩ := h3
    obtain ⟨c, hc⟩ := rational_of_three hv hind h1 h2 h3'
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hv hc
    have hP0 : cross m1 m2 m3 ≠ 0 := by
      intro h0; apply cross_ne_zero hind; rw [h0]; ext i; simp [zvec]
    obtain ⟨x, hx, t, ht⟩ := hrat _ hP0 (fun d hd c' hc' => hnp d hd (c * c') (by
      rw [hc, hc', smul_smul])) q
    refine ⟨x, hx, t / c, ?_⟩
    rw [hc, smul_smul, div_mul_cancel₀ _ hc0]; exact ht
  · -- two normals, not three: the hull's line space is the plane {m1, m2}^⊥
    unfold IntRankLeOne at hr
    push Not at hr
    obtain ⟨m1, m2, hm1, hm2, hind⟩ := hr
    set H := (span ℝ ({zvec m1, zvec m2} : Set E))ᗮ
    have hVH : lineSpan (hull v) ≤ H := by
      intro u hu
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, lineSpan_perp hm1 hu,
        lineSpan_perp hm2 hu]; ring
    have hdimH : Module.finrank ℝ H = 2 := by
      have h1 : Module.finrank ℝ (span ℝ ({zvec m1, zvec m2} : Set E)) + Module.finrank ℝ H =
          Module.finrank ℝ E := Submodule.finrank_add_finrank_orthogonal _
      have h2 : Module.finrank ℝ (span ℝ ({zvec m1, zvec m2} : Set E)) = 2 := by
        have hr : Set.range ![zvec m1, zvec m2] = ({zvec m1, zvec m2} : Set E) := by
          ext x; simp; exact or_comm
        rw [← hr, finrank_span_eq_card hind]; simp
      have h4 : Module.finrank ℝ E = 4 := by simp
      omega
    have hVeq : H ≤ lineSpan (hull v) := by
      have hc := codim_le_two h3
      have h1 := Submodule.finrank_add_finrank_orthogonal (K := lineSpan (hull v))
      have h4 : Module.finrank ℝ E = 4 := by simp
      have := Submodule.eq_of_le_of_finrank_le hVH (by omega)
      rw [this]
    -- integer directions in H
    obtain ⟨s, t, hst⟩ := exists_cross_ne hind
    set u1 := cross m1 m2 (Pi.single s 1)
    set u2 := cross m1 m2 (Pi.single t 1)
    have h2t : u2 t = 0 := cross_self m1 m2 t
    have h2s : u2 s ≠ 0 := by
      simp only [u2]; rw [cross_anti]; exact neg_ne_zero.2 hst
    obtain ⟨N, hN⟩ := exists_free_dir dirs (s := s) (t := t) hst h2t h2s
    set P := u1 + (N : ℤ) • u2
    have hP0 : P ≠ 0 := by
      intro h0
      have := congrFun h0 t
      simp [P, h2t] at this
      exact hst this
    have hPH : zvec P ∈ H := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
      have o1 : ⟪zvec m1, zvec P⟫ = 0 := by
        rw [inner_zvec]
        have : ∑ i, m1 i * P i = 0 := by
          have e1 := cross_orth1 m1 m2 (Pi.single s 1)
          have e2 := cross_orth1 m1 m2 (Pi.single t 1)
          simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          simp only [u1, u2] at *
          rw [show ∑ i, m1 i * cross m1 m2 (Pi.single s 1) i = 0 by
            rw [← e1]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
          rw [show ∑ i, m1 i * ((N : ℤ) * cross m1 m2 (Pi.single t 1) i) =
            (N : ℤ) * ∑ i, cross m1 m2 (Pi.single t 1) i * m1 i by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          rw [e2]; ring
        exact_mod_cast this
      have o2 : ⟪zvec m2, zvec P⟫ = 0 := by
        rw [inner_zvec]
        have : ∑ i, m2 i * P i = 0 := by
          have e1 := cross_orth2 m1 m2 (Pi.single s 1)
          have e2 := cross_orth2 m1 m2 (Pi.single t 1)
          simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          simp only [u1, u2] at *
          rw [show ∑ i, m2 i * cross m1 m2 (Pi.single s 1) i = 0 by
            rw [← e1]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
          rw [show ∑ i, m2 i * ((N : ℤ) * cross m1 m2 (Pi.single t 1) i) =
            (N : ℤ) * ∑ i, cross m1 m2 (Pi.single t 1) i * m2 i by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          rw [e2]; ring
        exact_mod_cast this
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, o1, o2]; ring
    refine line_meets_of_sub hVeq (fun q' => ?_) q
    obtain ⟨x, hx, t', ht'⟩ := hrat P hP0 hN q'
    exact ⟨t' • zvec P, H.smul_mem _ hPH, x, hx, ht'⟩

end

end Horizon.D4
