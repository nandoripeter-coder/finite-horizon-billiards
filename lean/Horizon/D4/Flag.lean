/-
  The dual-flag covering theorem (any real inner product space, any dimension).

  `U` a finite-dimensional subspace, `L ⊆ U` an additive subgroup, and
  `dual U L = {y ∈ U : ⟪x, y⟫ ∈ ℤ for all x ∈ L}`.  If the dual is discrete (finitely many elements in
  every ball), spans `U`, and has no nonzero element of squared norm `< m`, then every point of `U` is
  within squared distance `S (dim U) / m` of `L`, where `S 0 = 0`, `S (k+1) = 1/4 + 4/3 · S k`
  (`S 1 = 1/4`, `S 2 = 7/12`, `S 3 = 37/36`: the constants `c₂² , c₃²` of the k = 2, 3 cases).

  Proof (induction on the dimension): take a shortest nonzero `w` in the dual.
  (S) Minimality forces `⟪L, w⟫ = ℤ`; fix `x₀ ∈ L` with `⟪x₀, w⟫ = 1`.
  (D) The dual of `L₁ = L ∩ w^⊥` inside `U₁ = U ∩ w^⊥` is the projection of the dual of `L`: lift `y` to
      `y - ⟪x₀, y⟫ w`, then shift by an integer multiple of `w`.
  (R) Hence every nonzero element of the new dual has squared norm `≥ 3/4 ‖w‖²`.
  (F) Fibre step: round `⟪y, w⟫` to an integer `k`, move by `k x₀`, then use the inductive hypothesis in `U₁`.
  No lattice bases, covolumes or Smith forms are used.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal

namespace Horizon.D4.Flag

noncomputable section

open scoped RealInnerProductSpace
open Submodule Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual of `L` inside `U`. -/
def dual (U : Submodule ℝ F) (L : AddSubgroup F) : Set F :=
  {y | y ∈ U ∧ ∀ x ∈ L, ∃ k : ℤ, ⟪x, y⟫ = k}

/-- The covering constants. -/
def S : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 / 4 + 4 / 3 * S k

lemma S_nonneg : ∀ k, 0 ≤ S k
  | 0 => le_refl _
  | k + 1 => by have := S_nonneg k; simp only [S]; positivity

lemma S_three : S 3 = 37 / 36 := by norm_num [S]
lemma S_two : S 2 = 7 / 12 := by norm_num [S]

/-- Remove the `w`-component. -/
def perpL (w : F) : F →ₗ[ℝ] F where
  toFun y := y - (⟪y, w⟫ / ‖w‖ ^ 2) • w
  map_add' a b := by
    simp only [inner_add_left, add_div, add_smul]; abel
  map_smul' c a := by
    simp only [real_inner_smul_left, smul_sub, smul_smul, RingHom.id_apply]; congr 2; ring

lemma perpL_apply (w y : F) : perpL w y = y - (⟪y, w⟫ / ‖w‖ ^ 2) • w := rfl

lemma inner_perpL (w y : F) (hw : w ≠ 0) : ⟪perpL w y, w⟫ = 0 := by
  have h : ‖w‖ ^ 2 ≠ 0 := by positivity
  rw [perpL_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp; ring

lemma perpL_of_orth {w y : F} (h : ⟪y, w⟫ = 0) : perpL w y = y := by
  rw [perpL_apply, h, zero_div, zero_smul, sub_zero]

lemma decomp (w y : F) : y = perpL w y + (⟪y, w⟫ / ‖w‖ ^ 2) • w := by
  rw [perpL_apply]; abel

lemma norm_sq_add_orth {a w : F} (h : ⟪a, w⟫ = 0) (c : ℝ) :
    ‖a + c • w‖ ^ 2 = ‖a‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 := by
  rw [@norm_add_sq_real, real_inner_smul_right, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma mem_dual_zsmul {U : Submodule ℝ F} {L : AddSubgroup F} {w : F} (hw : w ∈ dual U L) (j : ℤ) :
    (j : ℝ) • w ∈ dual U L := by
  refine ⟨U.smul_mem _ hw.1, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hw.2 x hx
  exact ⟨j * k, by rw [real_inner_smul_right, hk]; push_cast; ring⟩

lemma mem_dual_add {U : Submodule ℝ F} {L : AddSubgroup F} {a b : F} (ha : a ∈ dual U L)
    (hb : b ∈ dual U L) : a + b ∈ dual U L := by
  refine ⟨U.add_mem ha.1 hb.1, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := ha.2 x hx
  obtain ⟨l, hl⟩ := hb.2 x hx
  exact ⟨k + l, by rw [inner_add_right, hk, hl]; push_cast; ring⟩

/-- **(S)** A shortest nonzero dual vector takes the value 1 on `L`. -/
lemma exists_one {U : Submodule ℝ F} {L : AddSubgroup F} {w : F} (hwd : w ∈ dual U L) (hw0 : w ≠ 0)
    (hmin : ∀ y ∈ dual U L, y ≠ 0 → ‖w‖ ≤ ‖y‖) : ∃ x₀ ∈ L, ⟪x₀, w⟫ = 1 := by
  -- some value is positive
  have hpos : ∃ g : ℕ, 0 < g ∧ ∃ x ∈ L, ⟪x, w⟫ = g := by
    by_contra hno
    push Not at hno
    have hall : ∀ x ∈ L, ⟪x, w⟫ = 0 := by
      intro x hx
      obtain ⟨k, hk⟩ := hwd.2 x hx
      rcases lt_trichotomy k 0 with h | h | h
      · exfalso
        have := hno k.natAbs (by omega) (-x) (L.neg_mem hx)
        apply this
        have h' : ((k.natAbs : ℕ) : ℤ) = -k := by omega
        rw [inner_neg_left, hk, show ((k.natAbs : ℕ) : ℝ) = (((k.natAbs : ℕ) : ℤ) : ℝ) from (Int.cast_natCast _).symm, h']
        push_cast; ring
      · rw [hk, h]; simp
      · exfalso
        have := hno k.natAbs (by omega) x hx
        apply this
        have h' : ((k.natAbs : ℕ) : ℤ) = k := by omega
        rw [hk, show ((k.natAbs : ℕ) : ℝ) = (((k.natAbs : ℕ) : ℤ) : ℝ) from (Int.cast_natCast _).symm, h']
    have hh : (1 / 2 : ℝ) • w ∈ dual U L :=
      ⟨U.smul_mem _ hwd.1, fun x hx => ⟨0, by rw [real_inner_smul_right, hall x hx]; simp⟩⟩
    have h1 := hmin _ hh (smul_ne_zero (by norm_num) hw0)
    rw [norm_smul] at h1
    have : 0 < ‖w‖ := norm_pos_iff.2 hw0
    norm_num at h1; linarith
  classical
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.find hpos := ⟨_, rfl⟩
  obtain ⟨hg0, xg, hxg, hgv⟩ := Nat.find_spec hpos
  rw [← hgdef] at hg0 hgv
  have hfm : ∀ g' : ℕ, g' < g → ¬ (0 < g' ∧ ∃ x ∈ L, ⟪x, w⟫ = g') := by
    intro g' h; rw [hgdef] at h; exact Nat.find_min hpos h
  -- every value is a multiple of g
  have hdiv : ∀ x ∈ L, ∃ q : ℤ, ⟪x, w⟫ = q * g := by
    intro x hx
    obtain ⟨v, hv⟩ := hwd.2 x hx
    refine ⟨v / g, ?_⟩
    have hr : v % (g : ℤ) = 0 := by
      by_contra hr
      have hr0 : 0 ≤ v % (g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hg0.ne')
      have hrg : v % (g : ℤ) < g := Int.emod_lt_of_pos _ (by exact_mod_cast hg0)
      have hval : ⟪x - (v / (g : ℤ)) • xg, w⟫ = ((v % (g : ℤ)).toNat : ℕ) := by
        rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hv, hgv]
        rw [show (((v % (g : ℤ)).toNat : ℕ) : ℝ) = ((v % (g : ℤ) : ℤ) : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hr0]]
        have := Int.emod_add_mul_ediv v (g : ℤ)
        have h2 : (v : ℝ) = ((v % (g : ℤ) : ℤ) : ℝ) + ((g : ℤ) * (v / (g : ℤ)) : ℤ) := by
          exact_mod_cast this.symm
        rw [h2]; push_cast; ring
      have hlt : (v % (g : ℤ)).toNat < g := by omega
      have := hfm _ hlt
      apply this
      exact ⟨by omega, _, L.sub_mem hx (L.zsmul_mem hxg _), hval⟩
    have := Int.emod_add_mul_ediv v (g : ℤ)
    rw [hr, zero_add] at this
    have h3 : (v : ℝ) = (((g : ℤ) * (v / (g : ℤ)) : ℤ) : ℝ) := by exact_mod_cast this.symm
    rw [hv, h3]; push_cast; ring
  -- so w / g is in the dual; minimality gives g = 1
  have hg1 : g = 1 := by
    by_contra hne
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast (show 2 ≤ g by omega)
    have hd : (1 / (g : ℝ)) • w ∈ dual U L := by
      refine ⟨U.smul_mem _ hwd.1, fun x hx => ?_⟩
      obtain ⟨q, hq⟩ := hdiv x hx
      refine ⟨q, ?_⟩
      rw [real_inner_smul_right, hq]; field_simp
    have h1 := hmin _ hd (smul_ne_zero (by positivity) hw0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    have : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have : 1 / (g : ℝ) * ‖w‖ < ‖w‖ := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨xg, hxg, ?_⟩
  rw [hgv]; exact_mod_cast hg1

/-- `L₁ = L ∩ w^⊥`. -/
def sect (L : AddSubgroup F) (w : F) : AddSubgroup F where
  carrier := {x | x ∈ L ∧ ⟪x, w⟫ = 0}
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [inner_add_left, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨L.zero_mem, inner_zero_left _⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [inner_neg_left, ha.2, neg_zero]⟩

/-- **(D)** Lifting a dual vector of the section. -/
lemma lift {U : Submodule ℝ F} {L : AddSubgroup F} {w x₀ : F} (hwd : w ∈ dual U L) (hw0 : w ≠ 0)
    (hx₀ : x₀ ∈ L) (h1 : ⟪x₀, w⟫ = 1) {y : F} (hy : y ∈ dual (U ⊓ (ℝ ∙ w)ᗮ) (sect L w)) :
    ∃ y' ∈ dual U L, perpL w y' = y ∧ |⟪y', w⟫| ≤ ‖w‖ ^ 2 / 2 := by
  have hyU : y ∈ U := (Submodule.mem_inf.1 hy.1).1
  have hyw : ⟪y, w⟫ = 0 := by
    have := (Submodule.mem_inf.1 hy.1).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]; exact this
  have hW : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw0; positivity
  set y1 := y + (-⟪x₀, y⟫) • w with hy1
  have hy1d : y1 ∈ dual U L := by
    refine ⟨U.add_mem hyU (U.smul_mem _ hwd.1), fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hwd.2 x hx
    have hkx : (k : ℝ) • x₀ ∈ L := by rw [Int.cast_smul_eq_zsmul]; exact L.zsmul_mem hx₀ k
    have hxs : x - (k : ℝ) • x₀ ∈ sect L w :=
      ⟨L.sub_mem hx hkx, by rw [inner_sub_left, real_inner_smul_left, hk, h1]; ring⟩
    obtain ⟨l, hl⟩ := hy.2 _ hxs
    refine ⟨l, ?_⟩
    rw [← hl, hy1, inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hk]
    ring
  set j := round (⟪y1, w⟫ / ‖w‖ ^ 2)
  refine ⟨y1 + ((-j : ℤ) : ℝ) • w, mem_dual_add hy1d (mem_dual_zsmul hwd _), ?_, ?_⟩
  · rw [hy1, add_assoc, ← add_smul, map_add, perpL_of_orth hyw, map_smul, perpL_apply,
      real_inner_self_eq_norm_sq, div_self hW.ne', one_smul, sub_self, smul_zero, add_zero]
  · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hr := abs_sub_round (⟪y1, w⟫ / ‖w‖ ^ 2)
    have e : ⟪y1, w⟫ + ((-j : ℤ) : ℝ) * ‖w‖ ^ 2 = (⟪y1, w⟫ / ‖w‖ ^ 2 - j) * ‖w‖ ^ 2 := by
      push_cast; rw [sub_mul, div_mul_cancel₀ _ hW.ne']; ring
    rw [e, abs_mul, abs_of_pos hW]
    nlinarith [abs_nonneg (⟪y1, w⟫ / ‖w‖ ^ 2 - j)]

/-- The perpendicular projection maps the dual into the dual of the section. -/
lemma perp_mem {U : Submodule ℝ F} {L : AddSubgroup F} {w : F} (hwd : w ∈ dual U L) (hw0 : w ≠ 0)
    {y : F} (hy : y ∈ dual U L) : perpL w y ∈ dual (U ⊓ (ℝ ∙ w)ᗮ) (sect L w) := by
  refine ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [perpL_apply]; exact U.sub_mem hy.1 (U.smul_mem _ hwd.1)
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact inner_perpL w y hw0
  · obtain ⟨k, hk⟩ := hy.2 x hx.1
    refine ⟨k, ?_⟩
    rw [perpL_apply, inner_sub_right, real_inner_smul_right, hx.2, mul_zero, sub_zero, hk]

/-- **The dual-flag covering theorem.** -/
theorem cover [FiniteDimensional ℝ F] : ∀ (n : ℕ) (U : Submodule ℝ F) (L : AddSubgroup F),
    finrank ℝ U = n → (∀ x ∈ L, x ∈ U) →
    (∀ R : ℝ, {y | y ∈ dual U L ∧ ‖y‖ ≤ R}.Finite) → U ≤ span ℝ (dual U L) →
    ∀ m : ℝ, 0 < m → (∀ y ∈ dual U L, y ≠ 0 → m ≤ ‖y‖ ^ 2) →
    ∀ y ∈ U, ∃ x ∈ L, ‖x - y‖ ^ 2 ≤ S n / m := by
  intro n
  induction n with
  | zero =>
    intro U L hn _ _ _ m _ _ y hy
    have : U = ⊥ := Submodule.finrank_eq_zero.1 hn
    subst this
    rw [Submodule.mem_bot] at hy
    exact ⟨0, L.zero_mem, by simp [hy, S]⟩
  | succ k ih =>
    intro U L hn hLU hfin hspan m hm hmd y hy
    -- a nonzero dual vector
    obtain ⟨y0, hy0d, hy00⟩ : ∃ y0 ∈ dual U L, y0 ≠ 0 := by
      by_contra hno
      push Not at hno
      have : span ℝ (dual U L) ≤ ⊥ := by
        rw [Submodule.span_le]; intro z hz; simp [hno z hz]
      have hU : U = ⊥ := le_bot_iff.1 (hspan.trans this)
      rw [hU, finrank_bot] at hn; omega
    -- a shortest one
    obtain ⟨w, ⟨⟨hwd, hwR⟩, hw0⟩, hwmin⟩ := Set.exists_min_image
      ({y | y ∈ dual U L ∧ ‖y‖ ≤ ‖y0‖} \ {0}) (fun y => ‖y‖) ((hfin _).subset Set.diff_subset)
      ⟨y0, ⟨hy0d, le_rfl⟩, hy00⟩
    replace hw0 : w ≠ 0 := hw0
    have hmin : ∀ y ∈ dual U L, y ≠ 0 → ‖w‖ ≤ ‖y‖ := by
      intro z hz hz0
      by_cases hle : ‖z‖ ≤ ‖y0‖
      · exact hwmin z ⟨⟨hz, hle⟩, hz0⟩
      · push Not at hle; linarith
    have hWpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hW : 0 < ‖w‖ ^ 2 := by positivity
    have hmW : m ≤ ‖w‖ ^ 2 := hmd w hwd hw0
    obtain ⟨x₀, hx₀, h1⟩ := exists_one hwd hw0 hmin
    -- the section
    set U₁ := U ⊓ (ℝ ∙ w)ᗮ with hU₁
    set L₁ := sect L w
    have hdim : finrank ℝ U₁ = k := by
      have hle : (ℝ ∙ w) ≤ U := (Submodule.span_singleton_le_iff_mem _ _).2 hwd.1
      have := Submodule.finrank_add_inf_finrank_orthogonal hle
      rw [finrank_span_singleton hw0, inf_comm] at this
      rw [hU₁]; omega
    have hL₁ : ∀ x ∈ L₁, x ∈ U₁ := fun x hx => Submodule.mem_inf.2 ⟨hLU x hx.1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hx.2⟩
    have hfin₁ : ∀ R : ℝ, {y | y ∈ dual U₁ L₁ ∧ ‖y‖ ≤ R}.Finite := by
      intro R
      refine ((hfin (R + ‖w‖)).image (perpL w)).subset ?_
      rintro z ⟨hz, hzR⟩
      obtain ⟨z', hz'd, hz'p, hz'w⟩ := lift hwd hw0 hx₀ h1 hz
      refine ⟨z', ⟨hz'd, ?_⟩, hz'p⟩
      have e := decomp w z'
      rw [hz'p] at e
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hW]
      have : |⟪z', w⟫| / ‖w‖ ^ 2 * ‖w‖ ≤ ‖w‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hW]; nlinarith
      linarith
    have hspan₁ : U₁ ≤ span ℝ (dual U₁ L₁) := by
      intro u hu
      have hu' := Submodule.mem_inf.1 hu
      have huw : ⟪u, w⟫ = 0 := by
        have := hu'.2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at this; exact this
      have : perpL w u ∈ (span ℝ (dual U L)).map (perpL w) := Submodule.mem_map_of_mem (hspan hu'.1)
      rw [Submodule.map_span] at this
      rw [perpL_of_orth huw] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨z, hz, rfl⟩
      exact perp_mem hwd hw0 hz
    have hmd₁ : ∀ z ∈ dual U₁ L₁, z ≠ 0 → 3 / 4 * ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      intro z hz hz0
      obtain ⟨z', hz'd, hz'p, hz'w⟩ := lift hwd hw0 hx₀ h1 hz
      have hz'0 : z' ≠ 0 := by rintro rfl; rw [map_zero] at hz'p; exact hz0 hz'p.symm
      have hl := hmin z' hz'd hz'0
      have e := decomp w z'
      rw [hz'p] at e
      have hn := norm_sq_add_orth (inner_perpL w z' hw0) (⟪z', w⟫ / ‖w‖ ^ 2)
      rw [hz'p, ← e] at hn
      have hsq : ‖w‖ ^ 2 ≤ ‖z'‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hc : (⟪z', w⟫ / ‖w‖ ^ 2) ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 / 4 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ⟪z', w⟫ ^ 2 ≤ (‖w‖ ^ 2 / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz'w 2
        nlinarith
      linarith
    -- the fibre step
    set c0 := round ⟪y, w⟫
    have hz : perpL w (y - (c0 : ℝ) • x₀) ∈ U₁ := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [perpL_apply]
        exact U.sub_mem (U.sub_mem hy (U.smul_mem _ (hLU x₀ hx₀))) (U.smul_mem _ hwd.1)
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact inner_perpL w _ hw0
    obtain ⟨x₁, hx₁, hd⟩ := ih U₁ L₁ hdim hL₁ hfin₁ hspan₁ (3 / 4 * ‖w‖ ^ 2) (by positivity) hmd₁ _ hz
    refine ⟨(c0 : ℝ) • x₀ + x₁, ?_, ?_⟩
    · rw [Int.cast_smul_eq_zsmul]; exact L.add_mem (L.zsmul_mem hx₀ _) hx₁.1
    · set z := perpL w (y - (c0 : ℝ) • x₀)
      set c := ⟪y - (c0 : ℝ) • x₀, w⟫ / ‖w‖ ^ 2
      have e : (c0 : ℝ) • x₀ + x₁ - y = (x₁ - z) + (-c) • w := by
        have := decomp w (y - (c0 : ℝ) • x₀)
        rw [neg_smul]
        calc (c0 : ℝ) • x₀ + x₁ - y = x₁ - (y - (c0 : ℝ) • x₀) := by abel
          _ = x₁ - (z + c • w) := by rw [← this]
          _ = (x₁ - z) + -(c • w) := by abel
      have horth : ⟪x₁ - z, w⟫ = 0 := by
        rw [inner_sub_left, hx₁.2, inner_perpL w _ hw0, sub_zero]
      rw [e, norm_sq_add_orth horth]
      have hcw : ⟪y - (c0 : ℝ) • x₀, w⟫ = ⟪y, w⟫ - c0 := by
        rw [inner_sub_left, real_inner_smul_left, h1, mul_one]
      have hr : |⟪y, w⟫ - c0| ≤ 1 / 2 := abs_sub_round _
      have hc2 : (-c) ^ 2 * ‖w‖ ^ 2 ≤ 1 / 4 / ‖w‖ ^ 2 := by
        rw [neg_sq, show c = (⟪y, w⟫ - c0) / ‖w‖ ^ 2 by rw [← hcw]]
        rw [div_pow, le_div_iff₀ hW]
        have : (⟪y, w⟫ - c0) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (⟪y, w⟫ - c0)]
        have hW2 : (‖w‖ ^ 2) ^ 2 ≠ 0 := by positivity
        field_simp
        nlinarith
      have hS := S_nonneg k
      calc ‖x₁ - z‖ ^ 2 + (-c) ^ 2 * ‖w‖ ^ 2 ≤ S k / (3 / 4 * ‖w‖ ^ 2) + 1 / 4 / ‖w‖ ^ 2 :=
            add_le_add hd hc2
        _ = (1 / 4 + 4 / 3 * S k) / ‖w‖ ^ 2 := by field_simp; ring
        _ ≤ (1 / 4 + 4 / 3 * S k) / m := by
            apply div_le_div_of_nonneg_left (by positivity) hm hmW
        _ = S (k + 1) / m := by simp only [S]

end

end Horizon.D4.Flag
