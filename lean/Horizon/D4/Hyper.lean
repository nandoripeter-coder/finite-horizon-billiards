/-
  d = 4, stage C.1–C.2: lines whose direction has integer rank ≤ 1.

  Write `ρ(v)` for the rank of the integer vectors orthogonal to `v`.  This file proves, for the
  D4*+6 skeleton (big balls at `0` and `(½,½,½,½)`, radius `4999/10000`), that every line of ℝ⁴
  with `ρ(v) ≤ 1` meets a ball:

  * `ρ = 0` (`line_meets_irrational`): `ℤ⁴ + ℝv` is dense (Kronecker), one ball suffices.
  * `ρ = 1` (`line_meets_hyper`): with `n` the (primitive) integer normal, the closure of the line
    mod ℤ⁴ is the whole hyperplane `n^⊥` through it (`hull_eq_perp`, from `Hull.exists_dual_family`),
    so the condition is a 1-D covering along `ℝn` (`skel_cover`): the heights `⟪centre, n⟫` of the
    two big balls fill `ℤ ∪ (ℤ + Σn/2)`, gaps ≤ ¼ or ≤ ½ < 0.4999·|n| (Σn even ⇒ |n|² ≥ 2).

  Directions with `ρ ≥ 2` (planes, rational directions) are the remaining part of the reduction.
-/

import Horizon.D4.Hull
import Horizon.D4.Final

namespace Horizon.D4

noncomputable section
open Kronecker Horizon.Hull Submodule Module
open scoped RealInnerProductSpace

/-- The closure of `ℤ⁴ + ℝv`. -/
def hull (v : E) : AddSubgroup E := (lineGroup v).topologicalClosure

lemma isClosed_hull (v : E) : IsClosed (hull v : Set E) :=
  (lineGroup v).isClosed_topologicalClosure

lemma mem_hull {v x : E} (hx : x ∈ lineGroup v) : x ∈ hull v :=
  (lineGroup v).le_topologicalClosure hx

lemma hull_span (v : E) : Submodule.span ℝ (hull v : Set E) = ⊤ := by
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq]
  refine Submodule.span_le.2 ?_
  rintro x ⟨j, rfl⟩
  exact Submodule.subset_span (mem_hull (by simpa using single_mem_lineGroup v j))

lemma v_mem_lineSpan (v : E) : v ∈ lineSpan (hull v) :=
  fun t => mem_hull (smul_mem_lineGroup v t)

/-- An integer vector, from its coordinates. -/
def zvec (m : Fin 4 → ℤ) : E := WithLp.toLp 2 (fun i => (m i : ℝ))

@[simp] lemma zvec_apply (m : Fin 4 → ℤ) (i : Fin 4) : zvec m i = (m i : ℝ) := rfl

lemma zvec_mem_lineGroup (v : E) (m : Fin 4 → ℤ) : zvec m ∈ lineGroup v :=
  ⟨m, 0, fun i => by simp⟩

lemma zvec_eq_toE (m : Fin 4 → ℤ) : zvec m = (V4.mk (m 0) (m 1) (m 2) (m 3)).toE := by
  ext i; fin_cases i <;> simp [zvec, V4.toE]

/-- A vector pairing integrally with the hull is an integer vector. -/
lemma int_of_dual {v q : E} (h : ∀ x ∈ hull v, ∃ n : ℤ, ⟪q, x⟫ = (n : ℝ)) :
    ∃ m : Fin 4 → ℤ, q = zvec m := by
  choose Q hQ using fun j => h _ (mem_hull (single_mem_lineGroup v j))
  refine ⟨Q, ?_⟩
  ext j
  rw [zvec_apply, ← inner_single q j, hQ j]

/-- **Integer rank at most one**: any two integer vectors orthogonal to `v` are dependent. -/
def IntRankLeOne (v : E) : Prop :=
  ∀ m1 m2 : Fin 4 → ℤ, ⟪zvec m1, v⟫ = 0 → ⟪zvec m2, v⟫ = 0 →
    ¬ LinearIndependent ℝ ![zvec m1, zvec m2]

/-- **The hull has codimension ≤ ρ(v)**, for `ρ ≤ 1`. -/
theorem codim_le_one {v : E} (hr : IntRankLeOne v) :
    Module.finrank ℝ (lineSpan (hull v))ᗮ ≤ 1 := by
  have hfam := exists_dual_family (isClosed_hull v) (hull_span v)
  obtain ⟨ι, hι, q, hind, hcard, hperp, hint⟩ := hfam
  by_contra hlt
  push_neg at hlt
  have h2 : 1 < Fintype.card ι := by rw [hcard]; exact hlt
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h2
  obtain ⟨mi, hmi⟩ := int_of_dual (hint i)
  obtain ⟨mj, hmj⟩ := int_of_dual (hint j)
  have hvi : ⟪zvec mi, v⟫ = 0 := by rw [← hmi]; exact hperp i v (v_mem_lineSpan v)
  have hvj : ⟪zvec mj, v⟫ = 0 := by rw [← hmj]; exact hperp j v (v_mem_lineSpan v)
  apply hr mi mj hvi hvj
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have := hind.comp ![i, j] hinj
  have heq : q ∘ ![i, j] = ![zvec mi, zvec mj] := by
    funext k; fin_cases k <;> simp [hmi, hmj]
  rw [heq] at this
  exact this

/-! ### ρ = 0 -/

/-- **Case ρ = 0.**  No nonzero integer vector is orthogonal to `v`: one ball blocks every line. -/
theorem line_meets_irrational {D : Int} {balls : List Ball} {bl : Ball} (hbl : bl ∈ balls)
    (hr : 0 < (bl.rn : ℝ) / bl.rd) {v : E}
    (hirr : ∀ m : Fin 4 → ℤ, (∑ i, (m i : ℝ) * v i) = 0 → m = 0) (q : E) :
    ∃ x ∈ Config D balls, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 := by
  set z : E := (D : ℝ)⁻¹ • bl.c.toE
  set r : ℝ := (bl.rn : ℝ) / bl.rd
  obtain ⟨w, hwball, hwmem⟩ := (Metric.dense_iff.1 (dense_lineGroup v hirr)) (q - z) r hr
  obtain ⟨m, t, hmt⟩ := hwmem
  set N : V4 := V4.mk (m 0) (m 1) (m 2) (m 3)
  have hw : w = N.toE + t • v := by
    ext i; fin_cases i <;> simpa [N] using hmt _
  refine ⟨(cen D bl N, r), ⟨bl, hbl, N, rfl⟩, -t, ?_⟩
  have : q + (-t) • v - cen D bl N = (q - z) - w := by rw [hw, cen]; module
  rw [dist_eq_norm, this, ← dist_eq_norm]
  simpa [dist_comm] using hwball

/-! ### ρ = 1 -/

/-- The closed subgroup on which `⟪n, ·⟫` is an integer. -/
def intPairing (n : E) : AddSubgroup E where
  carrier := {x | ∃ k : ℤ, ⟪n, x⟫ = (k : ℝ)}
  add_mem' := by
    rintro x y ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨j + k, by rw [inner_add_right, hj, hk]; push_cast; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨-k, by rw [inner_neg_right, hk]; push_cast; ring⟩

lemma isClosed_intPairing (n : E) : IsClosed (intPairing n : Set E) := by
  have : (intPairing n : Set E) = (fun x => ⟪n, x⟫) ⁻¹' (Set.range ((↑) : ℤ → ℝ)) := by
    ext x; simp [intPairing, eq_comm]
  rw [this]
  exact Real.isClosed_range_intCast.preimage (continuous_const.inner continuous_id)

lemma inner_zvec_int (n m : Fin 4 → ℤ) : ∃ k : ℤ, ⟪zvec n, zvec m⟫ = (k : ℝ) :=
  ⟨∑ i, n i * m i, by simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]⟩

/-- **The hull of a ρ = 1 line is the hyperplane `n^⊥`.** -/
theorem hull_eq_perp {v : E} (hr : IntRankLeOne v) {n : Fin 4 → ℤ} (hn : zvec n ≠ 0)
    (hperp : ⟪zvec n, v⟫ = 0) :
    lineSpan (hull v) = (Submodule.span ℝ ({zvec n} : Set E))ᗮ := by
  have hle : hull v ≤ intPairing (zvec n) := by
    refine AddSubgroup.topologicalClosure_minimal _ ?_ (isClosed_intPairing _)
    rintro x ⟨m, t, hx⟩
    obtain ⟨k, hk⟩ := inner_zvec_int n m
    refine ⟨k, ?_⟩
    have : x = zvec m + t • v := by ext i; simpa using hx i
    rw [this, inner_add_right, real_inner_smul_right, hperp, mul_zero, add_zero, hk]
  have hsub : lineSpan (hull v) ≤ (Submodule.span ℝ ({zvec n} : Set E))ᗮ := by
    intro u hu
    have hz : ⟪zvec n, u⟫ = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := hle (hu ((2 * ⟪zvec n, u⟫)⁻¹))
      rw [real_inner_smul_right] at hk
      have h2 : (2 * ⟪zvec n, u⟫)⁻¹ * ⟪zvec n, u⟫ = 1 / 2 := by field_simp
      rw [h2] at hk
      have h2k : (2 * k : ℤ) = 1 := by
        have : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith [hk]
        exact_mod_cast this
      omega
    exact (Submodule.mem_orthogonal _ _).2 (fun w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [real_inner_smul_left, hz, mul_zero])
  have hdimperp : Module.finrank ℝ ((Submodule.span ℝ ({zvec n} : Set E))ᗮ) = 3 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (K := Submodule.span ℝ ({zvec n} : Set E))
    rw [finrank_span_singleton hn] at h1
    have h4 : Module.finrank ℝ E = 4 := by simp
    omega
  have hdim : 3 ≤ Module.finrank ℝ (lineSpan (hull v)) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (K := lineSpan (hull v))
    have h4 : Module.finrank ℝ E = 4 := by simp
    have := codim_le_one hr
    omega
  exact Submodule.eq_of_le_of_finrank_le hsub (by rw [hdimperp]; exact hdim)

lemma norm_projP_le {p : E} (hp : ⟪p, p⟫ ≠ 0) (x : E) : ‖projP p x‖ ≤ ‖x‖ := by
  have h1 := norm_projP_sq hp x
  have hpp : 0 < ⟪p, p⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hp)
  have h2 : ‖projP p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h1, ← real_inner_self_eq_norm_sq]
    have : 0 ≤ ⟪x, p⟫ ^ 2 / ⟪p, p⟫ := div_nonneg (sq_nonneg _) hpp.le
    linarith
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg x, norm_nonneg (projP p x)]

lemma inner_projP_left' (v x : E) (hv : ⟪v, v⟫ ≠ 0) : ⟪projP v x, v⟫ = 0 := by
  simp only [projP, inner_sub_left, real_inner_smul_left]
  field_simp
  ring

lemma inner_projP_right {v n x : E} (hperp : ⟪n, v⟫ = 0) : ⟪projP v x, n⟫ = ⟪x, n⟫ := by
  have h' : ⟪v, n⟫ = 0 := by rw [real_inner_comm]; exact hperp
  simp [projP, inner_sub_left, real_inner_smul_left, h']

/-- Points of the hull orthogonal to `v` are approximated by projected integer vectors. -/
lemma exists_approx {v : E} (hvv : ⟪v, v⟫ ≠ 0) {w : E} (hw : w ∈ lineSpan (hull v))
    (hwv : ⟪w, v⟫ = 0) {ε : ℝ} (hε : 0 < ε) : ∃ m : Fin 4 → ℤ, ‖w - projP v (zvec m)‖ < ε := by
  have hwH : w ∈ hull v := lineSpan_le _ hw
  have hwcl : w ∈ closure ((lineGroup v : AddSubgroup E) : Set E) := by
    rw [← AddSubgroup.topologicalClosure_coe]; exact hwH
  obtain ⟨h, hh, hlt⟩ := Metric.mem_closure_iff.1 hwcl ε hε
  obtain ⟨m, t, hm⟩ := hh
  refine ⟨m, ?_⟩
  have hheq : h = zvec m + t • v := by ext i; simpa using hm i
  have hpw : projP v w = w := by simp [projP, hwv]
  have hph : projP v h = projP v (zvec m) := by
    rw [hheq, projP_add, projP_smul, projP_self hvv, smul_zero, add_zero]
  calc ‖w - projP v (zvec m)‖
      = ‖projP v (w - h)‖ := by rw [projP_sub, hpw, hph]
    _ ≤ ‖w - h‖ := norm_projP_le hvv _
    _ < ε := by rwa [dist_eq_norm] at hlt

/-- **Case ρ = 1, given the one-dimensional covering along `n`.** -/
theorem line_meets_hyper {D : Int} {B : List Ball} {v : E} (hv : v ≠ 0) (hr : IntRankLeOne v)
    {n : Fin 4 → ℤ} (hn : zvec n ≠ 0) (hperp : ⟪zvec n, v⟫ = 0)
    (hcov : ∀ s : ℝ, ∃ bl ∈ B, ∃ N₀ : V4,
        |s - ⟪cen D bl N₀, zvec n⟫| < ((bl.rn : ℝ) / bl.rd) * ‖zvec n‖)
    (q : E) :
    ∃ x ∈ Config D B, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 := by
  have hvv : ⟪v, v⟫ ≠ 0 := fun h => hv (inner_self_eq_zero.1 h)
  have hV := hull_eq_perp hr hn hperp
  obtain ⟨bl, hbl, N₀, hN₀⟩ := hcov ⟪q, zvec n⟫
  set z : E := cen D bl N₀ with hz
  set r : ℝ := (bl.rn : ℝ) / bl.rd with hrr
  set nn : ℝ := ‖zvec n‖ with hnn
  have hnn0 : 0 < nn := norm_pos_iff.2 hn
  have hnn2 : ⟪zvec n, zvec n⟫ = nn ^ 2 := real_inner_self_eq_norm_sq _
  set c : ℝ := ⟪q - z, zvec n⟫ / nn ^ 2 with hc
  have hcb : |c| * nn < r := by
    have h1 : |⟪q - z, zvec n⟫| < r * nn := by
      rw [inner_sub_left]; exact hN₀
    have h2 : |c| * nn = |⟪q - z, zvec n⟫| / nn := by
      rw [hc, abs_div, abs_of_pos (by positivity : (0:ℝ) < nn ^ 2)]
      field_simp
    rw [h2, div_lt_iff₀ hnn0]
    linarith
  set w : E := projP v (q - z) - c • zvec n with hw
  have hwn : ⟪zvec n, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, hnn2,
      real_inner_comm (projP v (q - z)) (zvec n), inner_projP_right hperp, hc]
    field_simp
    ring
  have hwv : ⟪w, v⟫ = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]
    exact inner_projP_left' v (q - z) hvv
  have hwV : w ∈ lineSpan (hull v) := by
    rw [hV]
    exact (Submodule.mem_orthogonal _ _).2 (fun u hu => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [real_inner_smul_left, hwn, mul_zero])
  obtain ⟨m₁, hm₁⟩ := exists_approx hvv hwV hwv (show (0:ℝ) < r - |c| * nn by linarith)
  set N₁ : V4 := V4.mk (m₁ 0) (m₁ 1) (m₁ 2) (m₁ 3)
  have hN₁ : zvec m₁ = N₁.toE := zvec_eq_toE m₁
  refine ⟨(cen D bl (N₀.add N₁), r), ⟨bl, hbl, N₀.add N₁, rfl⟩, line_meets hvv ?_⟩
  have hcen : cen D bl (N₀.add N₁) = z + zvec m₁ := by rw [hz, hN₁, cen_add]
  have hsplit : projP v (q - cen D bl (N₀.add N₁)) = (w - projP v (zvec m₁)) + c • zvec n := by
    rw [hcen, hw, show q - (z + zvec m₁) = (q - z) - zvec m₁ from by abel, projP_sub]
    abel
  have hcn : ‖c • zvec n‖ = |c| * nn := by rw [norm_smul, Real.norm_eq_abs]
  calc ‖projP v (q - cen D bl (N₀.add N₁))‖
      = ‖(w - projP v (zvec m₁)) + c • zvec n‖ := by rw [hsplit]
    _ ≤ ‖w - projP v (zvec m₁)‖ + ‖c • zvec n‖ := norm_add_le _ _
    _ < r := by rw [hcn]; linarith

end

end Horizon.D4
