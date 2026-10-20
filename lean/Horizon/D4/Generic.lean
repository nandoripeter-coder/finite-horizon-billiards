/-
  d = 4, Stage C2: the two big balls block every rational direction without a short D4 normal.

  The big balls (radius 0.4999) sit on D4* = {a/2 : a ∈ ℤ⁴, all aᵢ of one parity}.  For an integer
  direction `p`, put `U = p^⊥` and `L = π_U(D4*)`.  The dual of `L` in `U` is D4 ∩ p^⊥ (integer vectors
  with even coordinate sum), so if no nonzero vector of D4 ∩ p^⊥ has squared norm ≤ 4 the dual-flag
  theorem (`Flag.cover`, dimension 3, `S 3 = 37/36`, `m = 6`) puts every point of `U` within squared
  distance `37/216 < 0.4999²` of `L`: every line of direction `p` meets a big ball.
-/

import Horizon.D4.Flag
import Horizon.D4.SkelHyper

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace
open Submodule Module Horizon.D4.Flag

/-- Points of D4* (as `a / 2`, `a` of constant parity). -/
def Dst : AddSubgroup E where
  carrier := {x | ∃ a : Fin 4 → ℤ, (∀ i, a i % 2 = a 0 % 2) ∧ x = (1 / 2 : ℝ) • zvec a}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, fun i => ?_, ?_⟩
    · have := ha i; have := hb i; simp only [Pi.add_apply]; omega
    · rw [← smul_add]; congr 1; ext i; simp [zvec]
  zero_mem' := ⟨0, fun i => rfl, by ext i; simp [zvec]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, fun i => ?_, ?_⟩
    · have := ha i; simp only [Pi.neg_apply]; omega
    · rw [← smul_neg]; congr 1; ext i; simp [zvec]

lemma zvec_add (a b : Fin 4 → ℤ) : zvec (a + b) = zvec a + zvec b := by ext i; simp [zvec]
lemma zvec_smul2 (a : Fin 4 → ℤ) : zvec ((2 : ℤ) • a) = (2 : ℝ) • zvec a := by ext i; simp [zvec]

lemma inner_zvec (a b : Fin 4 → ℤ) : ⟪zvec a, zvec b⟫ = ((∑ i, a i * b i : ℤ) : ℝ) := by
  simp [zvec, PiLp.inner_apply, Fin.sum_univ_four]; ring

/-- Every point of D4* is the centre of a big ball. -/
lemma Dst_center {B : List Ball} (h0 : B0 ∈ B) (h1 : B1 ∈ B) {x : E} (hx : x ∈ Dst) :
    ∃ y ∈ Config 96 B, y.1 = x ∧ y.2 = 0.4999 := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hr : ((4999 : Int) : ℝ) / ((10000 : Int) : ℝ) = 0.4999 := by norm_num
  rcases Int.emod_two_eq_zero_or_one (a 0) with he | ho
  · refine ⟨_, ⟨B0, h0, ⟨a 0 / 2, a 1 / 2, a 2 / 2, a 3 / 2⟩, rfl⟩, ?_, by simp [B0]; norm_num⟩
    have h : ∀ i, (((a i / 2 : ℤ)) : ℝ) = (a i : ℝ) / 2 := fun i => by
      have : a i % 2 = 0 := (ha i).trans he
      have e : a i = 2 * (a i / 2) := by omega
      rw [eq_div_iff two_ne_zero]; nth_rewrite 2 [e]; push_cast; ring
    ext i; fin_cases i <;> simp [cen, B0, V4.toE, zvec, h] <;> ring
  · refine ⟨_, ⟨B1, h1, ⟨(a 0 - 1) / 2, (a 1 - 1) / 2, (a 2 - 1) / 2, (a 3 - 1) / 2⟩, rfl⟩, ?_,
      by simp [B1]; norm_num⟩
    have h : ∀ i, ((((a i - 1) / 2 : ℤ)) : ℝ) = (a i : ℝ) / 2 - 1 / 2 := fun i => by
      have : a i % 2 = 1 := (ha i).trans ho
      have e : a i - 1 = 2 * ((a i - 1) / 2) := by omega
      have e' : ((a i : ℤ) : ℝ) - 1 = 2 * ((((a i - 1) / 2 : ℤ)) : ℝ) := by exact_mod_cast e
      linarith
    ext i; fin_cases i <;> simp [cen, B1, V4.toE, zvec, h] <;> ring

/-- The projected lattice. -/
def Lp (p : E) : AddSubgroup E := Dst.map (perpL p).toAddMonoidHom

/-- No nonzero vector of D4 orthogonal to `P` has squared norm ≤ 4. -/
def NoShort (P : Fin 4 → ℤ) : Prop :=
  ∀ b : Fin 4 → ℤ, b ≠ 0 → ∑ i, b i * P i = 0 → (∑ i, b i) % 2 = 0 → 6 ≤ ∑ i, b i * b i

lemma inner_perpL_of_orth {p x y : E} (hy : ⟪y, p⟫ = 0) : ⟪perpL p x, y⟫ = ⟪x, y⟫ := by
  rw [perpL_apply, inner_sub_left, real_inner_smul_left, real_inner_comm y p, hy, mul_zero, sub_zero]

lemma mem_U {p y : E} : y ∈ (ℝ ∙ p)ᗮ ↔ ⟪y, p⟫ = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]

/-- The dual of `Lp` is D4 ∩ p^⊥. -/
lemma dual_Lp {p y : E} (hy : y ∈ dual (ℝ ∙ p)ᗮ (Lp p)) :
    ∃ b : Fin 4 → ℤ, y = zvec b ∧ (∑ i, b i) % 2 = 0 := by
  have hyp : ⟪y, p⟫ = 0 := mem_U.1 hy.1
  have hint : ∀ a : Fin 4 → ℤ, (∀ i, a i % 2 = a 0 % 2) → ∃ k : ℤ, ⟪(1 / 2 : ℝ) • zvec a, y⟫ = k := by
    intro a ha
    have hx : (1 / 2 : ℝ) • zvec a ∈ Dst := ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := hy.2 (perpL p ((1 / 2 : ℝ) • zvec a)) ⟨_, hx, rfl⟩
    exact ⟨k, by rw [← hk, inner_perpL_of_orth hyp]⟩
  -- coordinates are integers
  have hco : ∀ i, ∃ k : ℤ, y i = k := by
    intro i
    obtain ⟨k, hk⟩ := hint (Pi.single i 2) (fun j => by
      by_cases h : j = i <;> by_cases h' : (0 : Fin 4) = i <;> simp [Pi.single_apply, h, h'] <;> omega)
    refine ⟨k, ?_⟩
    rw [← hk, real_inner_smul_left, PiLp.inner_apply]
    simp [zvec, Pi.single_apply]; ring
  choose b hb using hco
  have hyb : y = zvec b := by ext i; simp [zvec, hb i]
  refine ⟨b, hyb, ?_⟩
  obtain ⟨k, hk⟩ := hint (fun _ => 1) (fun i => rfl)
  rw [hyb, real_inner_smul_left, inner_zvec] at hk
  have h3 : ((∑ i, (1 : ℤ) * b i : ℤ) : ℝ) = 2 * (k : ℝ) := by linarith
  have h2 : (∑ i, (1 : ℤ) * b i) = 2 * k := by exact_mod_cast h3
  simp only [one_mul] at h2
  omega

lemma abs_coord_le (y : E) (i : Fin 4) : |y i| ≤ ‖y‖ := by
  have h := EuclideanSpace.norm_eq y
  rw [h, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- **Generic directions.** -/
theorem generic_blocks {B : List Ball} (h0 : B0 ∈ B) (h1 : B1 ∈ B) {P : Fin 4 → ℤ} (hP : P ≠ 0)
    (hs : NoShort P) (q : E) :
    ∃ x ∈ Config 96 B, ∃ t : ℝ, dist (q + t • zvec P) x.1 < x.2 := by
  set p := zvec P
  have hp0 : p ≠ 0 := by
    intro h; apply hP; funext i
    have := congrArg (fun x : E => x i) h; simpa [p, zvec] using this
  haveI : Fact (finrank ℝ E = 3 + 1) := ⟨by simp⟩
  have hdim : finrank ℝ (ℝ ∙ p)ᗮ = 3 := finrank_orthogonal_span_singleton hp0
  have hLU : ∀ x ∈ Lp p, x ∈ (ℝ ∙ p)ᗮ := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_U.2 (inner_perpL p x hp0)
  -- finiteness
  have hfin : ∀ R : ℝ, {y | y ∈ dual (ℝ ∙ p)ᗮ (Lp p) ∧ ‖y‖ ≤ R}.Finite := by
    intro R
    refine ((Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-⌈R⌉) ⌈R⌉)
      (fun _ => Set.finite_Icc _ _)).image zvec).subset ?_
    rintro y ⟨hy, hyR⟩
    obtain ⟨b, rfl, -⟩ := dual_Lp hy
    refine ⟨b, fun i _ => ⟨?_, ?_⟩, rfl⟩
    · have h := (abs_coord_le (zvec b) i).trans hyR
      have : (b i : ℝ) ≤ R ∧ -R ≤ b i := by
        simp only [zvec_apply] at h; constructor <;> linarith [abs_le.1 h]
      have := Int.le_ceil R
      have : ((-⌈R⌉ : ℤ) : ℝ) ≤ b i := by push_cast; linarith
      exact_mod_cast this
    · have h := (abs_coord_le (zvec b) i).trans hyR
      simp only [zvec_apply] at h
      have := Int.le_ceil R
      have : (b i : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith [abs_le.1 h]
      exact_mod_cast this
  -- spanning
  have hspan : (ℝ ∙ p)ᗮ ≤ span ℝ (dual (ℝ ∙ p)ᗮ (Lp p)) := by
    obtain ⟨k, hk⟩ : ∃ k, P k ≠ 0 := by
      by_contra h; push Not at h; exact hP (funext h)
    -- n_i = 2 (P_k e_i - P_i e_k)
    let n : Fin 4 → (Fin 4 → ℤ) := fun i => fun j =>
      2 * (P k * (if j = i then 1 else 0) - P i * (if j = k then 1 else 0))
    have hn : ∀ i, zvec (n i) ∈ dual (ℝ ∙ p)ᗮ (Lp p) := by
      intro i
      have horth : ⟪zvec (n i), p⟫ = 0 := by
        rw [inner_zvec]; simp only [n]
        simp [Fin.sum_univ_four, Finset.sum_sub_distrib, mul_sub, sub_mul]
        fin_cases i <;> fin_cases k <;> simp <;> ring
      refine ⟨mem_U.2 horth, ?_⟩
      rintro _ ⟨x, ⟨a, -, rfl⟩, rfl⟩
      refine ⟨∑ j, a j * (P k * (if j = i then 1 else 0) - P i * (if j = k then 1 else 0)), ?_⟩
      simp only [AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe]
      rw [inner_perpL_of_orth horth, real_inner_smul_left, inner_zvec]
      simp only [n]; push_cast
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    intro u hu
    have hup : ⟪u, p⟫ = 0 := mem_U.1 hu
    have hu_eq : u = ∑ i, (u i / (2 * P k)) • zvec (n i) := by
      have hPk : (P k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hsum : ∑ i, u i * (P i : ℝ) = 0 := by
        rw [← hup, PiLp.inner_apply]; simp [p, zvec, mul_comm]
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        zvec_apply, n]
      push_cast
      have : ∀ i, u i / (2 * P k) * (2 * ((P k : ℝ) * (if j = i then 1 else 0) -
          (P i : ℝ) * (if j = k then 1 else 0))) =
          u i * (if j = i then 1 else 0) - (u i * P i) / P k * (if j = k then 1 else 0) := by
        intro i; field_simp
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, hsum]
      simp
    rw [hu_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hn i))
  -- the minimum
  have hmd : ∀ y ∈ dual (ℝ ∙ p)ᗮ (Lp p), y ≠ 0 → (6 : ℝ) ≤ ‖y‖ ^ 2 := by
    intro y hy hy0
    obtain ⟨b, rfl, hb⟩ := dual_Lp hy
    have hb0 : b ≠ 0 := by rintro rfl; apply hy0; ext i; simp [zvec]
    have horth : ∑ i, b i * P i = 0 := by
      have := mem_U.1 hy.1
      rw [inner_zvec] at this; exact_mod_cast this
    rw [norm_zvec_sq]; exact_mod_cast hs b hb0 horth hb
  -- apply the flag theorem at the projection of q
  have hqU : perpL p q ∈ (ℝ ∙ p)ᗮ := mem_U.2 (inner_perpL p q hp0)
  obtain ⟨x, ⟨c, hc, rfl⟩, hd⟩ :=
    cover 3 _ (Lp p) hdim hLU hfin hspan 6 (by norm_num) hmd (perpL p q) hqU
  obtain ⟨y, hy, hy1, hy2⟩ := Dst_center h0 h1 hc
  refine ⟨y, hy, ⟪c - q, p⟫ / ‖p‖ ^ 2, ?_⟩
  rw [S_three] at hd
  rw [hy1, hy2, dist_eq_norm]
  simp only [AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe] at hd
  have e : q + (⟪c - q, p⟫ / ‖p‖ ^ 2) • p - c = -(perpL p c - perpL p q) := by
    rw [← map_sub, perpL_apply]; abel
  rw [e, norm_neg]
  have h2 : ‖perpL p c - perpL p q‖ ^ 2 < 0.4999 ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2

end

end Horizon.D4
