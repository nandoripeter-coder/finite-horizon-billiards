/-
  d = 4, Stage C3 route 1: directions inside a special hyperplane `n^⊥`.

  The big balls on D4* meet every hyperplane translate `{⟨x, n⟩ = s}` within `g/2` in the `n`-coordinate
  (`g = ⟨x₀, n⟩` the D4*-spacing along `n`).  Inside the hyperplane, the translates of a centre by
  `M = D4* ∩ n^⊥`, projected along `p`, form a lattice in the plane `U' = n^⊥ ∩ p^⊥` whose dual consists of
  projections of D4 vectors orthogonal to `p` (`lift`).  If none of those has squared norm `< T`, the
  dual-flag theorem in dimension 2 (`S 2 = 7/12`) and Pythagoras give squared distance
  `≤ (g/2)²/|n|² + (7/12)/T < 0.4999²`.  "None has squared norm `< T`" is reduced to a finite box check
  (`boxOk`): every short candidate is in an explicit list `Zl`, and `p` is assumed orthogonal to none of them.
-/

import Horizon.D4.Generic

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace
open Submodule Module Horizon.D4.Flag

/-! ### The box check (integer arithmetic, `decide`) -/

def dotZ (a b : V4) : Int := a.a * b.a + a.b * b.b + a.c * b.c + a.d * b.d

/-- All `b ∈ [-2, 2]⁴`. -/
def box2 : List V4 :=
  let r : List Int := [-2, -1, 0, 1, 2]
  r.flatMap fun a => r.flatMap fun b => r.flatMap fun c => r.map fun d => ⟨a, b, c, d⟩

/-- Every `b` in the box with even sum, `0 < Gram(b,n) < T |n|²` (`T = Tn/Td`) and `G |⟨b,n⟩| ≤ |n|²`
is in `Zl`. -/
def boxOk (n : V4) (G Tn Td : Int) (Zl : List V4) : Bool :=
  box2.all fun b =>
    !((b.a + b.b + b.c + b.d) % 2 == 0 &&
      decide (0 < dotZ b b * dotZ n n - dotZ b n * dotZ b n) &&
      decide ((dotZ b b * dotZ n n - dotZ b n * dotZ b n) * Td < Tn * dotZ n n) &&
      decide (G * |dotZ b n| ≤ dotZ n n)) || Zl.contains b

def V4.toF (v : V4) : Fin 4 → ℤ := ![v.a, v.b, v.c, v.d]

lemma mem_box2 {b : Fin 4 → ℤ} (h : ∀ i, |b i| ≤ 2) :
    (⟨b 0, b 1, b 2, b 3⟩ : V4) ∈ box2 := by
  have hr : ∀ i, b i ∈ ([-2, -1, 0, 1, 2] : List Int) := fun i => by
    have := h i; rw [abs_le] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  simp only [box2, List.mem_flatMap, List.mem_map]
  exact ⟨b 0, hr 0, b 1, hr 1, b 2, hr 2, b 3, hr 3, rfl⟩

lemma boxOk_spec {n : V4} {G Tn Td : Int} {Zl : List V4} (h : boxOk n G Tn Td Zl = true)
    {b : Fin 4 → ℤ} (hb : ∀ i, |b i| ≤ 2) (hev : (b 0 + b 1 + b 2 + b 3) % 2 = 0)
    (h1 : 0 < dotZ ⟨b 0, b 1, b 2, b 3⟩ ⟨b 0, b 1, b 2, b 3⟩ * dotZ n n
      - dotZ ⟨b 0, b 1, b 2, b 3⟩ n * dotZ ⟨b 0, b 1, b 2, b 3⟩ n)
    (h2 : (dotZ ⟨b 0, b 1, b 2, b 3⟩ ⟨b 0, b 1, b 2, b 3⟩ * dotZ n n
      - dotZ ⟨b 0, b 1, b 2, b 3⟩ n * dotZ ⟨b 0, b 1, b 2, b 3⟩ n) * Td < Tn * dotZ n n)
    (h3 : G * |dotZ ⟨b 0, b 1, b 2, b 3⟩ n| ≤ dotZ n n) :
    (⟨b 0, b 1, b 2, b 3⟩ : V4) ∈ Zl := by
  have := List.all_eq_true.1 h _ (mem_box2 hb)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, List.contains_iff_mem] at this
  rcases this with ((((h | h) | h) | h) | h)
  · exact absurd hev h
  · exact absurd h1 h
  · exact absurd h2 h
  · exact absurd h3 h
  · exact h

/-! ### D4 = the dual of D4* -/

lemma mem_D4_of_pair {y : E} (h : ∀ x ∈ Dst, ∃ k : ℤ, ⟪x, y⟫ = k) :
    ∃ b : Fin 4 → ℤ, y = zvec b ∧ (∑ i, b i) % 2 = 0 := by
  have hint : ∀ a : Fin 4 → ℤ, (∀ i, a i % 2 = a 0 % 2) → ∃ k : ℤ, ⟪(1 / 2 : ℝ) • zvec a, y⟫ = k :=
    fun a ha => h _ ⟨a, ha, rfl⟩
  have hco : ∀ i, ∃ k : ℤ, y i = k := by
    intro i
    obtain ⟨k, hk⟩ := hint (Pi.single i 2) (fun j => by
      by_cases h : j = i <;> by_cases h' : (0 : Fin 4) = i <;> simp [h, h'])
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

lemma dotZ_eq (b : Fin 4 → ℤ) (n : V4) :
    dotZ ⟨b 0, b 1, b 2, b 3⟩ n = ∑ i, b i * n.toF i := by
  simp [dotZ, V4.toF, Fin.sum_univ_four]

lemma inner_zvec_toF (b : Fin 4 → ℤ) (n : V4) :
    ⟪zvec b, zvec n.toF⟫ = ((dotZ ⟨b 0, b 1, b 2, b 3⟩ n : ℤ) : ℝ) := by
  rw [inner_zvec, dotZ_eq]

lemma normsq_toF (n : V4) : ‖zvec n.toF‖ ^ 2 = (dotZ n n : ℝ) := by
  rw [norm_zvec_sq]; simp [dotZ, V4.toF, Fin.sum_univ_four]

lemma inner_toF (b : Fin 4 → ℤ) (n : V4) : ⟪zvec b, zvec n.toF⟫ = ((∑ i, b i * n.toF i : ℤ) : ℝ) :=
  inner_zvec _ _

/-- The integer normals `2 (P_k e_i - P_i e_k)` of `P`. -/
def nv (P : Fin 4 → ℤ) (k i : Fin 4) : Fin 4 → ℤ := fun j =>
  2 * (P k * (if j = i then 1 else 0) - P i * (if j = k then 1 else 0))

lemma nv_orth (P : Fin 4 → ℤ) (k i : Fin 4) : ∑ j, nv P k i j * P j = 0 := by
  simp only [nv]; fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_four] <;> ring

lemma u_eq_sum {P : Fin 4 → ℤ} {k : Fin 4} (hk : P k ≠ 0) {u : E} (hup : ⟪u, zvec P⟫ = 0) :
    u = ∑ i, (u i / (2 * P k)) • zvec (nv P k i) := by
  have hPk : (P k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hsum : ∑ i, u i * (P i : ℝ) = 0 := by
    rw [← hup, PiLp.inner_apply]; simp [zvec, mul_comm]
  ext j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    zvec_apply, nv]
  push_cast
  have : ∀ i, u i / (2 * P k) * (2 * ((P k : ℝ) * (if j = i then 1 else 0) -
      (P i : ℝ) * (if j = k then 1 else 0))) =
      u i * (if j = i then 1 else 0) - (u i * P i) / P k * (if j = k then 1 else 0) := by
    intro i; field_simp
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, hsum]
  simp

lemma norm_perpL_sq (w y : E) (hw : w ≠ 0) :
    ‖perpL w y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, w⟫ ^ 2 / ‖w‖ ^ 2 := by
  have hW : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw; positivity
  have e := norm_sq_add_orth (inner_perpL w y hw) (⟪y, w⟫ / ‖w‖ ^ 2)
  rw [← Flag.decomp] at e
  rw [e]; field_simp; ring

set_option maxHeartbeats 1000000 in
/-- **Route 1.** -/
theorem route1_blocks {B : List Ball} (h0 : B0 ∈ B) (h1 : B1 ∈ B)
    {n : V4} (hn0 : n.toF ≠ 0) {a0 : Fin 4 → ℤ} (ha0 : ∀ i, a0 i % 2 = a0 0 % 2) {G : ℤ}
    (hG : 0 < G) (hx0 : ∑ i, a0 i * n.toF i = G)
    (hDn : ∀ a : Fin 4 → ℤ, (∀ i, a i % 2 = a 0 % 2) → ∃ j : ℤ, ∑ i, a i * n.toF i = j * G)
    {Tn Td : ℤ} (hTd : 0 < Td) (hTn : 0 < Tn) {Zl : List V4} (hbox : boxOk n G Tn Td Zl = true)
    (hT9 : (Tn : ℝ) / Td + (dotZ n n : ℝ) / (G : ℝ) ^ 2 < 9)
    (hmarg : (G : ℝ) ^ 2 / (16 * (dotZ n n : ℝ)) + 7 / 12 * Td / Tn < 0.4999 ^ 2)
    {P : Fin 4 → ℤ} (hP : P ≠ 0) (hPn : ∑ i, P i * n.toF i = 0)
    (hZ : ∀ z ∈ Zl, ∑ i, z.toF i * P i ≠ 0) (q : E) :
    ∃ x ∈ Config 96 B, ∃ t : ℝ, dist (q + t • zvec P) x.1 < x.2 := by
  set nE := zvec n.toF with hnE
  set p := zvec P with hpdef
  have hnE0 : nE ≠ 0 := by
    intro h; apply hn0; funext i
    have := congrArg (fun x : E => x i) h; simpa [nE, zvec] using this
  have hp0 : p ≠ 0 := by
    intro h; apply hP; funext i
    have := congrArg (fun x : E => x i) h; simpa [p, zvec] using this
  have hN : ‖nE‖ ^ 2 = (dotZ n n : ℝ) := normsq_toF n
  have hNpos : (0 : ℝ) < dotZ n n := by rw [← hN]; have := norm_pos_iff.2 hnE0; positivity
  have hpn : ⟪nE, p⟫ = 0 := by
    rw [real_inner_comm, hpdef, hnE, inner_toF]; exact_mod_cast hPn
  have hnp : ⟪p, nE⟫ = 0 := by rw [real_inner_comm]; exact hpn
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  have hTR : (0 : ℝ) < (Tn : ℝ) / Td := by
    have : (0 : ℝ) < Tn := by exact_mod_cast hTn
    have : (0 : ℝ) < Td := by exact_mod_cast hTd
    positivity
  -- the plane U' and the lattice L'
  set U' := (ℝ ∙ p)ᗮ ⊓ (ℝ ∙ nE)ᗮ with hU'
  set M := sect Dst nE
  set L' := M.map (perpL p).toAddMonoidHom
  have memU' : ∀ {y : E}, y ∈ U' ↔ ⟪y, p⟫ = 0 ∧ ⟪y, nE⟫ = 0 := by
    intro y; rw [Submodule.mem_inf, mem_U, mem_U]
  haveI : Fact (finrank ℝ E = 3 + 1) := ⟨by simp⟩
  have hdim : finrank ℝ U' = 2 := by
    have hle : (ℝ ∙ p) ≤ (ℝ ∙ nE)ᗮ := by
      rw [Submodule.span_singleton_le_iff_mem]; exact mem_U.2 hnp
    have := Submodule.finrank_add_inf_finrank_orthogonal hle
    rw [finrank_span_singleton hp0, finrank_orthogonal_span_singleton (n := 3) hnE0] at this
    rw [hU']; omega
  have hLU : ∀ x ∈ L', x ∈ U' := by
    rintro _ ⟨x, hx, rfl⟩
    refine memU'.2 ⟨inner_perpL p x hp0, ?_⟩
    simp only [AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe]
    rw [inner_perpL_of_orth hpn]; exact hx.2
  -- x0
  set x0 : E := (1 / 2 : ℝ) • zvec a0
  have hx0D : x0 ∈ Dst := ⟨a0, ha0, rfl⟩
  have hx0n : ⟪x0, nE⟫ = (G : ℝ) / 2 := by
    rw [real_inner_smul_left, inner_toF, hx0]; ring
  -- heights of D4* along n
  have hheight : ∀ x ∈ Dst, ∃ j : ℤ, ⟪x, nE⟫ = j * ((G : ℝ) / 2) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨j, hj⟩ := hDn a ha
    exact ⟨j, by rw [real_inner_smul_left, inner_toF, hj]; push_cast; ring⟩
  -- the lift: dual vectors are projections of D4 vectors orthogonal to P
  have hlift : ∀ y ∈ dual U' L', ∃ b : Fin 4 → ℤ, (∑ i, b i) % 2 = 0 ∧ ∑ i, b i * P i = 0 ∧
      (G : ℝ) * |⟪zvec b, nE⟫| ≤ dotZ n n ∧ y = perpL nE (zvec b) := by
    intro y hy
    obtain ⟨hyp, hyn⟩ := memU'.1 hy.1
    set k := round (⟪x0, y⟫)
    set t := ((k : ℝ) - ⟪x0, y⟫) / ((G : ℝ) / 2)
    set y' := y + t • nE
    have hpair : ∀ x ∈ Dst, ∃ m : ℤ, ⟪x, y'⟫ = m := by
      intro x hx
      obtain ⟨j, hj⟩ := hheight x hx
      have hjx : (j : ℝ) • x0 ∈ Dst := by
        rw [Int.cast_smul_eq_zsmul]; exact Dst.zsmul_mem hx0D j
      have hxm : x - (j : ℝ) • x0 ∈ M :=
        ⟨Dst.sub_mem hx hjx, by rw [inner_sub_left, real_inner_smul_left, hx0n, hj]; ring⟩
      obtain ⟨l, hl⟩ := hy.2 _ ⟨_, hxm, rfl⟩
      simp only [AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe] at hl
      rw [inner_perpL_of_orth hyp] at hl
      refine ⟨l + j * k, ?_⟩
      have e1 : ⟪x, y'⟫ = ⟪x - (j : ℝ) • x0, y⟫ + j * (⟪x0, y⟫ + t * ((G : ℝ) / 2)) := by
        simp only [y', inner_add_right, real_inner_smul_right, hj, inner_sub_left,
          real_inner_smul_left]
        ring
      have e2 : ⟪x0, y⟫ + t * ((G : ℝ) / 2) = k := by
        simp only [t]; field_simp; ring
      rw [e1, hl, e2]; push_cast; ring
    obtain ⟨b, hb, hbev⟩ := mem_D4_of_pair hpair
    refine ⟨b, hbev, ?_, ?_, ?_⟩
    · have : ⟪zvec b, p⟫ = 0 := by
        rw [← hb]; simp only [y', inner_add_left, real_inner_smul_left, hyp, hpn, mul_zero, add_zero]
      rw [hpdef, inner_zvec] at this; exact_mod_cast this
    · rw [← hb]
      have : ⟪y', nE⟫ = t * dotZ n n := by
        simp only [y', inner_add_left, hyn, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hN]
      rw [this, abs_mul, abs_of_pos hNpos]
      have ht : |t| ≤ 1 / G := by
        simp only [t]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (G : ℝ) / 2), div_le_div_iff₀
          (by positivity) hGR]
        have := abs_sub_round (⟪x0, y⟫)
        rw [abs_sub_comm] at this; nlinarith
      calc (G : ℝ) * (|t| * dotZ n n) = (G * |t|) * dotZ n n := by ring
        _ ≤ 1 * dotZ n n := by
          apply mul_le_mul_of_nonneg_right _ hNpos.le
          rw [le_div_iff₀ hGR] at ht; linarith
        _ = dotZ n n := one_mul _
    · rw [← hb]; simp only [y']
      rw [map_add, perpL_of_orth hyn, map_smul, perpL_apply, real_inner_self_eq_norm_sq,
        div_self (by positivity : ‖nE‖ ^ 2 ≠ 0), one_smul, sub_self, smul_zero, add_zero]
  -- lower bound T on the dual
  have hmd : ∀ y ∈ dual U' L', y ≠ 0 → (Tn : ℝ) / Td ≤ ‖y‖ ^ 2 := by
    intro y hy hy0
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hbev, hbP, hbn, rfl⟩ := hlift y hy
    have hnorm := norm_perpL_sq nE (zvec b) hnE0
    rw [hN] at hnorm
    have hbb : ‖zvec b‖ ^ 2 = (dotZ ⟨b 0, b 1, b 2, b 3⟩ ⟨b 0, b 1, b 2, b 3⟩ : ℝ) := by
      rw [norm_zvec_sq]; simp [dotZ, Fin.sum_univ_four]
    have hbnE : ⟪zvec b, nE⟫ = (dotZ ⟨b 0, b 1, b 2, b 3⟩ n : ℝ) := inner_zvec_toF b n
    have hbsq : dotZ ⟨b 0, b 1, b 2, b 3⟩ ⟨b 0, b 1, b 2, b 3⟩ =
        b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3 := rfl
    have hpos : 0 < ‖perpL nE (zvec b)‖ ^ 2 := by have := norm_pos_iff.2 hy0; positivity
    rw [hbnE] at hbn
    have hev : (b 0 + b 1 + b 2 + b 3) % 2 = 0 := by
      simpa [Fin.sum_univ_four] using hbev
    have hZb : (⟨b 0, b 1, b 2, b 3⟩ : V4) ∉ Zl := by
      intro hm; apply hZ _ hm
      simpa [V4.toF, Fin.sum_univ_four] using hbP
    have hspec := fun h2b => boxOk_spec hbox (b := b) h2b hev
    generalize hBb : dotZ ⟨b 0, b 1, b 2, b 3⟩ ⟨b 0, b 1, b 2, b 3⟩ = Bb at *
    generalize hBn : dotZ ⟨b 0, b 1, b 2, b 3⟩ n = Bn at *
    generalize hNn : dotZ n n = Nn at *
    have hgram : ‖perpL nE (zvec b)‖ ^ 2 * (Nn : ℝ) = (Bb : ℝ) * Nn - (Bn : ℝ) * Bn := by
      rw [hnorm, hbb, hbnE]; field_simp
    have hc1 : 0 < Bb * Nn - Bn * Bn := by
      have : (0 : ℝ) < (Bb : ℝ) * Nn - (Bn : ℝ) * Bn := by rw [← hgram]; positivity
      exact_mod_cast this
    have hc2 : (Bb * Nn - Bn * Bn) * Td < Tn * Nn := by
      have hTdR : (0 : ℝ) < Td := by exact_mod_cast hTd
      have : ((Bb : ℝ) * Nn - (Bn : ℝ) * Bn) * Td < Tn * Nn := by
        rw [← hgram]
        have := mul_lt_mul_of_pos_right hlt hNpos
        rw [div_mul_eq_mul_div, lt_div_iff₀ hTdR] at this
        nlinarith
      exact_mod_cast this
    have hc3 : G * |Bn| ≤ Nn := by exact_mod_cast hbn
    have hbox2 : ∀ i, |b i| ≤ 2 := by
      have hBn2 : (Bn : ℝ) * Bn ≤ (Nn : ℝ) * Nn / ((G : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h' : |(Bn : ℝ)| * G ≤ Nn := by linarith [hbn]
        have := mul_self_le_mul_self (by positivity) h'
        nlinarith [abs_mul_abs_self (Bn : ℝ)]
      have hBb9 : (Bb : ℝ) < 9 := by
        have e : (Bb : ℝ) = ‖perpL nE (zvec b)‖ ^ 2 + (Bn : ℝ) * Bn / Nn := by
          field_simp; linarith [hgram]
        have : (Bn : ℝ) * Bn / Nn ≤ (Nn : ℝ) / (G : ℝ) ^ 2 := by
          rw [div_le_iff₀ hNpos]; calc (Bn : ℝ) * Bn ≤ (Nn : ℝ) * Nn / (G : ℝ) ^ 2 := hBn2
            _ = (Nn : ℝ) / (G : ℝ) ^ 2 * Nn := by ring
        linarith
      have hBbZ : Bb < 9 := by exact_mod_cast hBb9
      replace hBbZ : b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3 < 9 := by
        first | linarith [hBbZ, hbsq, hBb] | omega
      have h2 : ∀ x : ℤ, x * x < 9 → |x| ≤ 2 := fun x hx => by
        rw [abs_le]; constructor <;> nlinarith
      have q0 := mul_self_nonneg (b 0); have q1 := mul_self_nonneg (b 1)
      have q2 := mul_self_nonneg (b 2); have q3 := mul_self_nonneg (b 3)
      intro i; fin_cases i
      · exact h2 _ (by simp; linarith)
      · exact h2 _ (by simp; linarith)
      · exact h2 _ (by simp; linarith)
      · exact h2 _ (by simp; linarith)
    exact hZb (hspec hbox2 hc1 hc2 hc3)
  -- finiteness
  have hfin : ∀ R : ℝ, {y | y ∈ dual U' L' ∧ ‖y‖ ≤ R}.Finite := by
    intro R
    set K := ⌈R + ‖nE‖⌉
    refine ((Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-K) K)
      (fun _ => Set.finite_Icc _ _)).image (fun b => perpL nE (zvec b))).subset ?_
    rintro y ⟨hy, hyR⟩
    obtain ⟨b, -, -, hbn, rfl⟩ := hlift y hy
    have hnb : ‖zvec b‖ ≤ R + ‖nE‖ := by
      have e := Flag.decomp nE (zvec b)
      calc ‖zvec b‖ = ‖perpL nE (zvec b) + (⟪zvec b, nE⟫ / ‖nE‖ ^ 2) • nE‖ := by rw [← e]
        _ ≤ ‖perpL nE (zvec b)‖ + ‖(⟪zvec b, nE⟫ / ‖nE‖ ^ 2) • nE‖ := norm_add_le _ _
        _ ≤ R + ‖nE‖ := by
          apply add_le_add hyR
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖nE‖ ^ 2)]
          have hnn : 0 < ‖nE‖ := norm_pos_iff.2 hnE0
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : |⟪zvec b, nE⟫| ≤ ‖nE‖ ^ 2 := by
            rw [hN]
            have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
            nlinarith [abs_nonneg ⟪zvec b, nE⟫]
          nlinarith
    refine ⟨b, fun i _ => ⟨?_, ?_⟩, rfl⟩
    · have h := (abs_coord_le (zvec b) i).trans hnb
      simp only [zvec_apply] at h
      have := Int.le_ceil (R + ‖nE‖)
      have : ((-K : ℤ) : ℝ) ≤ b i := by push_cast; linarith [abs_le.1 h]
      exact_mod_cast this
    · have h := (abs_coord_le (zvec b) i).trans hnb
      simp only [zvec_apply] at h
      have := Int.le_ceil (R + ‖nE‖)
      have : (b i : ℝ) ≤ ((K : ℤ) : ℝ) := by linarith [abs_le.1 h]
      exact_mod_cast this
  -- spanning
  have hspan : U' ≤ span ℝ (dual U' L') := by
    obtain ⟨k, hk⟩ : ∃ k, P k ≠ 0 := by
      by_contra h; push Not at h; exact hP (funext h)
    have hmem : ∀ i, perpL nE (zvec (nv P k i)) ∈ dual U' L' := by
      intro i
      have horth : ⟪zvec (nv P k i), p⟫ = 0 := by
        rw [hpdef, inner_zvec]; exact_mod_cast nv_orth P k i
      have hyp : ⟪perpL nE (zvec (nv P k i)), p⟫ = 0 := by
        rw [inner_perpL_of_orth hnp, horth]
      refine ⟨memU'.2 ⟨hyp, inner_perpL nE _ hnE0⟩, ?_⟩
      rintro _ ⟨x, ⟨⟨a, -, rfl⟩, hxn⟩, rfl⟩
      simp only [AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe]
      rw [inner_perpL_of_orth hyp, real_inner_comm, inner_perpL_of_orth hxn,
        real_inner_comm, real_inner_smul_left, inner_zvec]
      refine ⟨∑ j, a j * (P k * (if j = i then 1 else 0) - P i * (if j = k then 1 else 0)), ?_⟩
      simp only [nv]; push_cast
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    intro u hu
    obtain ⟨hup, hun⟩ := memU'.1 hu
    have e := u_eq_sum hk hup
    have e2 : u = ∑ i, (u i / (2 * P k)) • perpL nE (zvec (nv P k i)) := by
      conv_lhs => rw [← perpL_of_orth hun, e]
      rw [map_sum]; simp only [map_smul]
    rw [e2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem i))
  -- the fibre: a D4* point at the right height
  set K0 := round (⟪q, nE⟫ / ((G : ℝ) / 2))
  set c0 : E := (K0 : ℝ) • x0
  have hc0 : c0 ∈ Dst := by
    show (K0 : ℝ) • x0 ∈ Dst
    rw [Int.cast_smul_eq_zsmul]; exact Dst.zsmul_mem hx0D K0
  set s := ⟪q - c0, nE⟫
  have hG2 : (0 : ℝ) < (G : ℝ) / 2 := by positivity
  have hs : |s| ≤ (G : ℝ) / 4 := by
    have h := abs_sub_round (⟪q, nE⟫ / ((G : ℝ) / 2))
    have e : s = (⟪q, nE⟫ / ((G : ℝ) / 2) - K0) * ((G : ℝ) / 2) := by
      rw [sub_mul, div_mul_cancel₀ _ hG2.ne']
      simp only [s, c0, inner_sub_left, real_inner_smul_left, hx0n]
    rw [e, abs_mul, abs_of_pos hG2]
    calc |⟪q, nE⟫ / ((G : ℝ) / 2) - K0| * ((G : ℝ) / 2) ≤ 1 / 2 * ((G : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h hG2.le
      _ = (G : ℝ) / 4 := by ring
  set yt := perpL p (perpL nE (q - c0))
  have hyt : yt ∈ U' := by
    refine memU'.2 ⟨inner_perpL p _ hp0, ?_⟩
    rw [inner_perpL_of_orth hpn]; exact inner_perpL nE _ hnE0
  obtain ⟨x, ⟨lam, hlam, rfl⟩, hd⟩ :=
    cover 2 U' L' hdim hLU hfin hspan _ hTR hmd yt hyt
  simp only [AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe] at hd
  rw [S_two] at hd
  have hc : c0 + lam ∈ Dst := Dst.add_mem hc0 hlam.1
  obtain ⟨y, hyC, hy1, hy2⟩ := Dst_center h0 h1 hc
  refine ⟨y, hyC, ⟪c0 + lam - q, p⟫ / ‖p‖ ^ 2, ?_⟩
  rw [hy1, hy2, dist_eq_norm]
  have e1 : q + (⟪c0 + lam - q, p⟫ / ‖p‖ ^ 2) • p - (c0 + lam) = -(perpL p (c0 + lam - q)) := by
    rw [perpL_apply]; abel
  have e2 : perpL p (c0 + lam - q) = (perpL p lam - yt) + (-(s / ‖nE‖ ^ 2)) • nE := by
    have hq : q - c0 = perpL nE (q - c0) + (s / ‖nE‖ ^ 2) • nE := Flag.decomp nE (q - c0)
    have : c0 + lam - q = lam - (q - c0) := by abel
    rw [this, map_sub, hq, map_add, map_smul, perpL_of_orth hpn]
    simp only [yt]; rw [neg_smul]; abel
  have horth : ⟪perpL p lam - yt, nE⟫ = 0 := by
    rw [inner_sub_left, inner_perpL_of_orth hpn, hlam.2, (memU'.1 hyt).2, sub_zero]
  rw [e1, norm_neg, e2]
  have hsq : (-(s / ‖nE‖ ^ 2)) ^ 2 * ‖nE‖ ^ 2 ≤ (G : ℝ) ^ 2 / (16 * dotZ n n) := by
    rw [neg_sq, div_pow, hN]
    have : s ^ 2 ≤ ((G : ℝ) / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd' : ‖perpL p lam - yt‖ ^ 2 ≤ 7 / 12 * Td / Tn := by
    have : (7 / 12 : ℝ) / ((Tn : ℝ) / Td) = 7 / 12 * Td / Tn := by field_simp
    linarith
  have hlt : ‖perpL p lam - yt + (-(s / ‖nE‖ ^ 2)) • nE‖ ^ 2 < 0.4999 ^ 2 := by
    rw [norm_sq_add_orth horth]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt

end

end Horizon.D4
