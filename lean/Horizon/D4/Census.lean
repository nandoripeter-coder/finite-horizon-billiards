/-
  d = 4, Stage C3: one exceptional plane `H = {n, z}^⊥` with integer basis `a, b`, from decidable data.

  Every integer `P ≠ 0` in `H` that is parallel to no listed direction is blocked by the skeleton:
  `Δ P = α'' a + β'' b` (Cramer), normalise to coprime `(α, β)` and `P' = α a + β b ∥ P`; if `|P'|²` is
  at least the cap, route 2 applies (with the margin certificate `d0` on the shrunk skeleton); otherwise
  `(α, β)` lies in an explicit box, and the box check `boxPlane` finds a certificate for `±P'` or a listed
  direction parallel to it.
-/

import Horizon.D4.Assemble

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

/-- Every line of direction `v` meets the configuration. -/
def Blocked (D : Int) (S : List Ball) (v : E) : Prop :=
  ∀ q : E, ∃ x ∈ Config D S, ∃ t : ℝ, dist (q + t • v) x.1 < x.2

lemma blocked_of_smul {D : Int} {S : List Ball} {v : E} {c : ℝ} (h : Blocked D S (c • v)) :
    Blocked D S v := by
  intro q
  obtain ⟨x, hx, t, ht⟩ := h q
  exact ⟨x, hx, t * c, by rw [mul_smul]; exact ht⟩

def intRange (lo hi : Int) : List Int := (List.range (hi - lo + 1).toNat).map (fun i : ℕ => lo + (i : Int))

lemma mem_intRange {lo hi x : Int} (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ intRange lo hi :=
  List.mem_map.2 ⟨(x - lo).toNat, List.mem_range.2
    (show (x - lo).toNat < (hi - lo + 1).toNat by omega), show lo + ((x - lo).toNat : Int) = x by omega⟩

lemma bound_of_sq {x A : Int} (hA : 0 ≤ A) (h : x * x < (A + 1) * (A + 1)) : -A ≤ x ∧ x ≤ A := by
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

lemma dot_self_nonneg (v : V4) : 0 ≤ dot v v := by
  simp only [dot]; nlinarith [mul_self_nonneg v.a, mul_self_nonneg v.b, mul_self_nonneg v.c, mul_self_nonneg v.d]

/-- `α a + β b` -/
def comb2 (α β : Int) (a b : V4) : V4 := V4.add' (V4.smul α a) (V4.smul β b)

def gram (a b : V4) : Int := dot a a * dot b b - dot a b * dot a b

/-- The census box of one plane. -/
def boxPlane (a b : V4) (A Bd capN capD : Int) (certs dirs : List Dir) : Bool :=
  (intRange (-A) A).all fun α => (intRange (-Bd) Bd).all fun β =>
    !(Int.gcd α β == 1 && decide (dot (comb2 α β a b) (comb2 α β a b) * capD < capN)) ||
    certs.any (fun d => d.p == comb2 α β a b || d.p == V4.smul (-1) (comb2 α β a b)) ||
    dirs.any (fun d => parallel (comb2 α β a b) d.p && d.p != ⟨0, 0, 0, 0⟩)

lemma toE_ne_zero {v : V4} (h : v ≠ ⟨0, 0, 0, 0⟩) : v.toE ≠ 0 := by
  intro h0; apply h
  have e := fun i => congrArg (fun x : E => x i) h0
  have a := e 0; have b := e 1; have c := e 2; have d := e 3
  simp [V4.toE] at a b c d
  cases v; simp_all

lemma toF_toE (v : V4) : zvec v.toF = v.toE := by
  ext i; fin_cases i <;> simp [zvec, V4.toF, V4.toE]

lemma sum_toF (u v : V4) : ∑ k, u.toF k * v.toF k = dot u v := by
  simp [V4.toF, dot, Fin.sum_univ_four]

/-- **One exceptional plane.** -/
theorem plane_blocks {skel : List Ball} {dirs certs : List Dir}
    (hskel : ∀ b ∈ skel, 0 < b.rd ∧ 0 ≤ b.rn) {rmin : ℝ} (hrmin : ∀ b ∈ skel, rmin ≤ (b.rn : ℝ) / b.rd)
    (hcerts : ∀ d ∈ certs, 0 < dot d.p d.p ∧ checkDir 96 skel d = true)
    {n z a b : V4} {d0 : Dir} {α0 β0 δn δd capN capD A Bd : Int}
    (hδd : 0 < δd) (hδn : 0 < δn) (hcapD : 0 < capD) (hcapN : 0 < capN)
    (hsh : ∀ b ∈ skel, 0 ≤ b.rn * δd - δn * b.rd)
    (hd0 : checkDir 96 (skel.map (shrink δn δd)) d0 = true) (hd0p : 0 < dot d0.p d0.p)
    (hp0 : d0.p = comb2 α0 β0 a b)
    (han : dot a n = 0) (haz : dot a z = 0) (hbn : dot b n = 0) (hbz : dot b z = 0)
    (hG : dot n n * dot z z - dot n z * dot n z ≠ 0) (hΔ : det4 a b n z ≠ 0) (hGab : 0 < gram a b)
    (hr0 : 0 ≤ rmin - (δn : ℝ) / δd)
    (hcapR : (gram a b : ℝ) * capD ≤
      4 * capN * (2 * (rmin - (δn : ℝ) / δd) * ((δn : ℝ) / δd) + ((δn : ℝ) / δd) ^ 2))
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bd) (hA : capN * dot b b < (A + 1) * (A + 1) * gram a b * capD)
    (hB : capN * dot a a < (Bd + 1) * (Bd + 1) * gram a b * capD)
    (hbox : boxPlane a b A Bd capN capD certs dirs = true)
    {P : V4} (hP : P ≠ ⟨0, 0, 0, 0⟩) (hPn : dot P n = 0) (hPz : dot P z = 0)
    (hnp : ∀ d ∈ dirs, ∀ c : ℝ, P.toE ≠ c • d.p.toE) : Blocked 96 skel P.toE := by
  -- coefficients
  have hc := plane_coeffs han haz hbn hbz hPn hPz hG
  set Δ := det4 a b n z
  set A2 := det4 P b n z
  set B2 := det4 a P n z
  have hAB : A2 ≠ 0 ∨ B2 ≠ 0 := by
    by_contra h; push Not at h
    apply hP
    rw [h.1, h.2] at hc
    simp only [V4.smul, V4.add', zero_mul, add_zero, V4.mk.injEq] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    cases P; simp_all
  obtain ⟨g, α, β, i, j, hg, hα, hβ, hij⟩ := coprime_coeffs hAB
  set P' := comb2 α β a b
  have hPP' : V4.smul Δ P = V4.smul g P' := by
    rw [hc, hα, hβ]; simp only [V4.smul, V4.add', P', comb2, V4.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hΔR : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hPE : P'.toE = ((Δ : ℝ) / g) • P.toE := by
    have := congrArg V4.toE hPP'
    rw [toE_smul, toE_smul] at this
    rw [div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ hgR, one_smul]
  -- it suffices to block P'
  suffices hP'b : Blocked 96 skel P'.toE by
    rw [hPE] at hP'b; exact blocked_of_smul hP'b
  have hrd : ∀ b ∈ skel, 0 < b.rd := fun b hb => (hskel b hb).1
  set δ : ℝ := (δn : ℝ) / δd
  by_cases hbig : capN ≤ dot P' P' * capD
  · -- route 2
    have hP'0 : P'.toF ≠ 0 := by
      intro h0
      have : dot P' P' = 0 := by rw [← sum_toF]; simp [h0]
      rw [this, zero_mul] at hbig; omega
    intro q
    have h2 := route2_blocks (D := 96) (S := skel) (S' := skel.map (shrink δn δd)) (δ := δ)
      (r0 := rmin - δ) (by positivity) hr0
      (fun x hx => config_shrink hδd hrd hx)
      (by
        rintro x ⟨b', hb', N, rfl⟩
        obtain ⟨bb, hbb, rfl⟩ := List.mem_map.1 hb'
        have h1 := hrmin bb hbb
        have hrdR : (0 : ℝ) < bb.rd := by exact_mod_cast hrd bb hbb
        have hδdR : (0 : ℝ) < δd := by exact_mod_cast hδd
        simp only [shrink]; push_cast
        have : ((bb.rn : ℝ) * δd - δn * bb.rd) / (bb.rd * δd) = (bb.rn : ℝ) / bb.rd - δ := by
          simp only [δ]; field_simp
        rw [this]; linarith)
      (a := a.toF) (b := b.toF) (p0 := d0.p.toE)
      (by
        rw [hp0, comb2, toE_add', toE_smul, toE_smul, ← toF_toE a, ← toF_toE b]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (fun q => checkDir_sound (by norm_num)
        (fun bb hbb => by
          obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hbb
          exact ⟨by simp only [shrink]; exact mul_pos (hrd b0 hb0) hδd, hsh b0 hb0⟩) hd0p hd0 q)
      (P := P'.toF) (α := α) (β := β) (i := i) (j := j)
      (by rw [toF_toE, toF_toE, toF_toE]; simp only [P', comb2, toE_add', toE_smul])
      hP'0 hij
      (by
        rw [sum_toF, sum_toF, sum_toF, toF_toE]
        have hPd : ‖P'.toE‖ ^ 2 = (dot P' P' : ℝ) := by
          rw [← real_inner_self_eq_norm_sq, inner_toE']
        rw [hPd]
        have hcD : (0 : ℝ) < capD := by exact_mod_cast hcapD
        have hcN : (0 : ℝ) < capN := by exact_mod_cast hcapN
        have hbigR : (capN : ℝ) ≤ dot P' P' * capD := by exact_mod_cast hbig
        have hPpos : (0 : ℝ) < dot P' P' := by nlinarith
        have hg' : ((dot a a * dot b b - dot a b ^ 2 : ℤ) : ℝ) = gram a b := by
          simp only [gram]; push_cast; ring
        rw [hg', div_le_iff₀ (by positivity)]
        have hR : 0 ≤ 2 * (rmin - δ) * δ + δ ^ 2 := by
          have : 0 < δ := by positivity
          nlinarith
        calc (gram a b : ℝ) = (gram a b : ℝ) * capD / capD := by field_simp
          _ ≤ 4 * capN * (2 * (rmin - δ) * δ + δ ^ 2) / capD := by
              apply div_le_div_of_nonneg_right hcapR hcD.le
          _ ≤ (2 * (rmin - δ) * δ + δ ^ 2) * (4 * dot P' P') := by
              rw [div_le_iff₀ hcD]; nlinarith) q
    rw [toF_toE] at h2; exact h2
  · -- the census box
    push Not at hbig
    have hgabR : 0 < gram a b := hGab
    have hαb : α * α < (A + 1) * (A + 1) := by
      have h1 := coeff_bound a b α β
      have hbb : 0 ≤ dot b b := dot_self_nonneg b
      by_contra hc'; push Not at hc'
      have : (A + 1) * (A + 1) * gram a b * capD ≤ α * α * gram a b * capD := by
        apply mul_le_mul_of_nonneg_right _ hcapD.le
        exact mul_le_mul_of_nonneg_right hc' hGab.le
      have h3 : α * α * gram a b * capD ≤ dot P' P' * dot b b * capD := by
        apply mul_le_mul_of_nonneg_right _ hcapD.le; exact h1
      have h4 : dot P' P' * dot b b * capD ≤ capN * dot b b := by
        have := mul_le_mul_of_nonneg_right hbig.le hbb
        nlinarith
      linarith
    have hβb : β * β < (Bd + 1) * (Bd + 1) := by
      have h1 := coeff_bound b a β α
      have hsw : V4.add' (V4.smul β b) (V4.smul α a) = P' := by
        simp only [P', comb2, V4.add', V4.smul, V4.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      rw [hsw] at h1
      have hgs : dot b b * dot a a - dot b a * dot b a = gram a b := by simp only [gram, dot]; ring
      rw [hgs] at h1
      have haa : 0 ≤ dot a a := dot_self_nonneg a
      by_contra hc'; push Not at hc'
      have : (Bd + 1) * (Bd + 1) * gram a b * capD ≤ β * β * gram a b * capD := by
        apply mul_le_mul_of_nonneg_right _ hcapD.le
        exact mul_le_mul_of_nonneg_right hc' hGab.le
      have h3 : β * β * gram a b * capD ≤ dot P' P' * dot a a * capD := by
        apply mul_le_mul_of_nonneg_right _ hcapD.le; exact h1
      have h4 : dot P' P' * dot a a * capD ≤ capN * dot a a := by
        have := mul_le_mul_of_nonneg_right hbig.le haa
        nlinarith
      linarith
    have hαr : α ∈ intRange (-A) A := mem_intRange (bound_of_sq hA0 hαb).1 (bound_of_sq hA0 hαb).2
    have hβr : β ∈ intRange (-Bd) Bd := mem_intRange (bound_of_sq hB0 hβb).1 (bound_of_sq hB0 hβb).2
    have hgcd : Int.gcd α β = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]; exact ⟨j, -i, by linarith⟩
    have hb1 := List.all_eq_true.1 hbox α hαr
    have hb2 := List.all_eq_true.1 hb1 β hβr
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at hb2
    rcases hb2 with ((h | h) | ⟨d, hd, h⟩) | ⟨d, hd, hpar, hd0'⟩
    · exact absurd hgcd h
    · exact absurd hbig h
    · obtain ⟨hdp, hdc⟩ := hcerts d hd
      rcases h with h | h
      · intro q
        have := checkDir_sound (by norm_num) hskel hdp hdc q
        rw [h] at this; exact this
      · have hb := checkDir_sound (D := 96) (by norm_num) hskel hdp hdc
        rw [h, toE_smul] at hb
        exact blocked_of_smul hb
    · exfalso
      obtain ⟨c, hcd⟩ := parallel_spec hpar hd0'
      apply hnp d hd (((g : ℝ) / Δ) * c)
      rw [← smul_smul, ← hcd, hPE, smul_smul, div_mul_div_comm, mul_comm (g : ℝ), div_self
        (mul_ne_zero hΔR hgR), one_smul]

end

end Horizon.D4
