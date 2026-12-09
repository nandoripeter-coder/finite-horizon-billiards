/-
  d = 4: assembly for tables on the finer grid `DG = 3 000 000 = 96 · 31 250` (the 774-ball table).

  * `config96_sub`: the two big balls `B0, B1` of the 984-ball development (denominator 96, radius 0.4999) are the
    same point–radius pairs as `B0g, B1g` at denominator `DG`; so every result proved for `Config 96 [B0, B1]`
    (rank ≤ 1, generic directions, route 1) transfers to any skeleton containing `B0g, B1g`.
  * `skeletonReduction_ofG`: `Final2.skeletonReduction_of` at denominator `DG`.
  * `finite_horizon_ofG`: `Final.finite_horizon_of` with "skeleton ⊆ table" weakened to "every skeleton ball has a
    table ball with the same centre and at least its radius" (the auxiliary balls `B0g, B1g` of radius 0.4999 sit
    inside the table's big balls of radius 0.499915).
-/

import Horizon.D4.Final
import Horizon.D4.Final2

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

def DG : Int := 3000000

def B0g : Ball := ⟨⟨0, 0, 0, 0⟩, 4999, 10000⟩
def B1g : Ball := ⟨⟨1500000, 1500000, 1500000, 1500000⟩, 4999, 10000⟩

lemma config96_sub {skel : List Ball} (h0 : B0g ∈ skel) (h1 : B1g ∈ skel) :
    Config 96 [B0, B1] ⊆ Config DG skel := by
  rintro x ⟨b, hb, n, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨B0g, h0, n, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, by simp [B0, B0g]⟩
    ext i; fin_cases i <;> simp [cen, B0, B0g, V4.toE, DG]
  · refine ⟨B1g, h1, n, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, by simp [B1, B1g]⟩
    ext i; fin_cases i <;> simp [cen, B1, B1g, V4.toE, DG] <;> norm_num

theorem skeletonReduction_ofG {skel : List Ball} {dirs : List Dir} (h0 : B0g ∈ skel) (h1 : B1g ∈ skel)
    (hrest : ReductionRest DG skel dirs) : SkeletonReduction DG skel dirs := by
  intro q v hv hnp
  by_cases hr : IntRankLeOne v
  · obtain ⟨x, hx, t, ht⟩ := skel_rank_le_one (B := [B0, B1]) (by simp) (by simp) hv hr q
    exact ⟨x, config96_sub h0 h1 hx, t, ht⟩
  · exact hrest q v hv hr hnp

/-- A skeleton ball is dominated by a table ball: same centre, radius at most the table ball's. -/
def Dominated (skel balls : List Ball) : Prop :=
  ∀ b ∈ skel, ∃ b' ∈ balls, b'.c = b.c ∧ (b.rn : ℝ) / b.rd ≤ (b'.rn : ℝ) / b'.rd

lemma config_dominated {D : Int} {skel balls : List Ball} (h : Dominated skel balls) {x : E × ℝ}
    (hx : x ∈ Config D skel) : ∃ y ∈ Config D balls, y.1 = x.1 ∧ x.2 ≤ y.2 := by
  obtain ⟨b, hb, n, rfl⟩ := hx
  obtain ⟨b', hb', hc, hr⟩ := h b hb
  exact ⟨(cen D b' n, (b'.rn : ℝ) / b'.rd), ⟨b', hb', n, rfl⟩, by simp [cen, hc], hr⟩

theorem finite_horizon_ofG {D : Int} (hD : 0 < D) {balls skel : List Ball} {dirs : List Dir}
    (hb : ∀ b ∈ balls, 0 < b.rd ∧ 0 ≤ b.rn)
    (hcert : ∀ d ∈ dirs, 0 < dot d.p d.p ∧ checkDir D balls d = true)
    (hsk : Dominated skel balls) (hred : SkeletonReduction D skel dirs)
    (q v : E) (hv : v ≠ 0) :
    ∃ x ∈ Config D balls, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 := by
  by_cases hpar : ∃ d ∈ dirs, ∃ c : ℝ, v = c • d.p.toE
  · obtain ⟨d, hd, c, rfl⟩ := hpar
    have hc : c ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨x, hx, t, ht⟩ := checkDir_sound hD hb (hcert d hd).1 (hcert d hd).2 q
    refine ⟨x, hx, t / c, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ t hc]
  · push_neg at hpar
    obtain ⟨x, hx, t, ht⟩ := hred q v hv hpar
    obtain ⟨y, hy, h1, h2⟩ := config_dominated hsk hx
    exact ⟨y, hy, t, by rw [h1]; linarith⟩

/-- The skeleton's least radius, from a decidable integer check (rmin = 100098 / 10^6). -/
lemma rmin_of_check {skel : List Ball}
    (h : (skel.all fun b => decide (0 < b.rd) && decide (100098 * b.rd ≤ b.rn * 1000000)) = true) :
    ∀ b ∈ skel, (100098 / 1000000 : ℝ) ≤ (b.rn : ℝ) / b.rd := by
  intro b hb
  have hb' := List.all_eq_true.1 h b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  have hrd : (0 : ℝ) < b.rd := by exact_mod_cast hb'.1
  rw [div_le_div_iff₀ (by norm_num) hrd]
  have := hb'.2
  exact_mod_cast (by linarith : (100098 : ℤ) * b.rd ≤ b.rn * 1000000)

/-- Decidable form of `Dominated`. -/
def dominatedB (skel balls : List Ball) : Bool :=
  skel.all fun b => decide (0 < b.rd) && balls.any fun b' =>
    decide (b'.c = b.c) && decide (0 < b'.rd) && decide (b.rn * b'.rd ≤ b'.rn * b.rd)

lemma dominated_of_check {skel balls : List Ball} (h : dominatedB skel balls = true) :
    Dominated skel balls := by
  intro b hb
  have h1 := List.all_eq_true.1 h b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  obtain ⟨hrd, b', hb', ⟨hc, hrd'⟩, hle⟩ := h1
  refine ⟨b', hb', hc, ?_⟩
  rw [div_le_div_iff₀ (by exact_mod_cast hrd) (by exact_mod_cast hrd')]
  exact_mod_cast hle

end

end Horizon.D4
