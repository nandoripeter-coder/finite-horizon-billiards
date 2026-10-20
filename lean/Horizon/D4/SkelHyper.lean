/-
  d = 4: the D4*+6 skeleton blocks every line whose direction has integer rank ≤ 1.

  The two big balls `B₀ = (0, r)` and `B₁ = ((½,½,½,½), r)`, `r = 4999/10000`, are all that is used.
  For a nonzero integer normal `n`, divide out the gcd: `n = g n'` with a Bezout vector `e`,
  `⟪e, n'⟫ = 1`.  The heights `⟪centre, n'⟫` of the translates of `B₀` are `ℤ`, those of `B₁` are
  `ℤ + σ/2`, `σ = Σ n'ᵢ`.
    * `σ` odd: heights `½ℤ`, every `s` within `¼ < r ≤ r |n'|`.
    * `σ` even: heights `ℤ`, every `s` within `½ < r √2 ≤ r |n'|`, since `|n'|² ≡ σ` (mod 2) and
      `n' ≠ 0` force `|n'|² ≥ 2`.
-/

import Horizon.D4.Hyper

namespace Horizon.D4

noncomputable section
open Kronecker
open scoped RealInnerProductSpace

/-- The two big skeleton balls. -/
def B0 : Ball := ⟨⟨0, 0, 0, 0⟩, 4999, 10000⟩
def B1 : Ball := ⟨⟨48, 48, 48, 48⟩, 4999, 10000⟩

/-- **Divide out the gcd, with a Bezout vector.** -/
lemma exists_prim (n : Fin 4 → ℤ) (hn : n ≠ 0) :
    ∃ (g : ℤ) (n' e : Fin 4 → ℤ), 0 < g ∧ (∀ i, n i = g * n' i) ∧ ∑ i, e i * n' i = 1 := by
  set g1 := Int.gcd (n 0) (n 1)
  set g2 := Int.gcd (g1 : ℤ) (n 2)
  set g3 := Int.gcd (g2 : ℤ) (n 3)
  set g : ℤ := (g3 : ℤ)
  have d0 : g ∣ n 0 := dvd_trans (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_left _ _)
    (Int.gcd_dvd_left _ _))
  have d1 : g ∣ n 1 := dvd_trans (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_left _ _)
    (Int.gcd_dvd_right _ _))
  have d2 : g ∣ n 2 := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have d3 : g ∣ n 3 := Int.gcd_dvd_right _ _
  have hbez : g = n 0 * (Int.gcdA (n 0) (n 1) * Int.gcdA (g1 : ℤ) (n 2) * Int.gcdA (g2 : ℤ) (n 3))
      + n 1 * (Int.gcdB (n 0) (n 1) * Int.gcdA (g1 : ℤ) (n 2) * Int.gcdA (g2 : ℤ) (n 3))
      + n 2 * (Int.gcdB (g1 : ℤ) (n 2) * Int.gcdA (g2 : ℤ) (n 3))
      + n 3 * Int.gcdB (g2 : ℤ) (n 3) := by
    have h1 := Int.gcd_eq_gcd_ab (n 0) (n 1)
    have h2 := Int.gcd_eq_gcd_ab (g1 : ℤ) (n 2)
    have h3 := Int.gcd_eq_gcd_ab (g2 : ℤ) (n 3)
    simp only [g, g3] at *
    rw [h3, h2, h1]; ring
  have hg0 : g ≠ 0 := by
    intro h0
    apply hn
    funext i
    have hz : ∀ j, n j = 0 := by
      intro j
      fin_cases j
      · exact zero_dvd_iff.1 (h0 ▸ d0)
      · exact zero_dvd_iff.1 (h0 ▸ d1)
      · exact zero_dvd_iff.1 (h0 ▸ d2)
      · exact zero_dvd_iff.1 (h0 ▸ d3)
    simp [hz i]
  have hgpos : 0 < g := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hg0)
  choose a0 ha0 using d0; choose a1 ha1 using d1; choose a2 ha2 using d2; choose a3 ha3 using d3
  refine ⟨g, ![a0, a1, a2, a3],
    ![Int.gcdA (n 0) (n 1) * Int.gcdA (g1 : ℤ) (n 2) * Int.gcdA (g2 : ℤ) (n 3),
      Int.gcdB (n 0) (n 1) * Int.gcdA (g1 : ℤ) (n 2) * Int.gcdA (g2 : ℤ) (n 3),
      Int.gcdB (g1 : ℤ) (n 2) * Int.gcdA (g2 : ℤ) (n 3), Int.gcdB (g2 : ℤ) (n 3)], hgpos, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [ha0, ha1, ha2, ha3]
  · apply mul_left_cancel₀ hg0
    rw [mul_one]
    conv_rhs => rw [hbez]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [ha0, ha1, ha2, ha3]; ring

lemma norm_zvec_sq (m : Fin 4 → ℤ) : ‖zvec m‖ ^ 2 = ((∑ i, m i * m i : ℤ) : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp [Fin.sum_univ_four, zvec, sq]

lemma inner_cen_zvec (b : Ball) (N : V4) (n : Fin 4 → ℤ) :
    ⟪cen 96 b N, zvec n⟫ = ((b.c.a * n 0 + b.c.b * n 1 + b.c.c * n 2 + b.c.d * n 3 : ℤ) : ℝ) / 96
      + ((N.a * n 0 + N.b * n 1 + N.c * n 2 + N.d * n 3 : ℤ) : ℝ) := by
  simp [cen, PiLp.inner_apply, Fin.sum_univ_four, V4.toE]
  ring

/-- `N = a • e` as a `V4`. -/
def smulE (a : ℤ) (e : Fin 4 → ℤ) : V4 := ⟨a * e 0, a * e 1, a * e 2, a * e 3⟩

lemma pair_smulE (a : ℤ) (e n : Fin 4 → ℤ) (he : ∑ i, e i * n i = 1) :
    (smulE a e).a * n 0 + (smulE a e).b * n 1 + (smulE a e).c * n 2 + (smulE a e).d * n 3 = a := by
  simp only [Fin.sum_univ_four] at he
  simp only [smulE]
  linear_combination a * he

/-- **The skeleton's one-dimensional covering** along a normal with a Bezout vector. -/
theorem skel_cover {B : List Ball} (h0 : B0 ∈ B) (h1 : B1 ∈ B) {n e : Fin 4 → ℤ}
    (hn : n ≠ 0) (he : ∑ i, e i * n i = 1) (s : ℝ) :
    ∃ bl ∈ B, ∃ N₀ : V4, |s - ⟪cen 96 bl N₀, zvec n⟫| < ((bl.rn : ℝ) / bl.rd) * ‖zvec n‖ := by
  set σ : ℤ := n 0 + n 1 + n 2 + n 3
  have hnorm2 := norm_zvec_sq n
  set S : ℤ := ∑ i, n i * n i
  have hS1 : 1 ≤ S := by
    have hne : ∃ i, n i ≠ 0 := by
      by_contra h; push_neg at h; exact hn (funext h)
    obtain ⟨i, hi⟩ := hne
    have hpos : ∀ j, 0 ≤ n j * n j := fun j => mul_self_nonneg _
    have : 1 ≤ n i * n i := by
      rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
    calc (1 : ℤ) ≤ n i * n i := this
      _ ≤ S := Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  have hnn : 1 ≤ ‖zvec n‖ := by
    have : (1 : ℝ) ≤ ‖zvec n‖ ^ 2 := by rw [hnorm2]; exact_mod_cast hS1
    nlinarith [norm_nonneg (zvec n)]
  have hr : ((4999 : Int) : ℝ) / ((10000 : Int) : ℝ) = 0.4999 := by norm_num
  rcases Int.emod_two_eq_zero_or_one σ with hev | hod
  · -- σ even: S ≥ 2, heights ℤ, ball B₀
    have hS2 : 2 ≤ S := by
      have e : ∀ x : ℤ, ∃ k, x * x - x = 2 * k := fun x => by
        obtain ⟨k, hk⟩ := Int.even_mul_pred_self x
        exact ⟨k, by linarith [hk]⟩
      obtain ⟨k0, hk0⟩ := e (n 0); obtain ⟨k1, hk1⟩ := e (n 1)
      obtain ⟨k2, hk2⟩ := e (n 2); obtain ⟨k3, hk3⟩ := e (n 3)
      have hT : S = σ + 2 * (k0 + k1 + k2 + k3) := by
        simp only [S, σ, Fin.sum_univ_four]; linarith
      omega
    have hnn2 : (2 : ℝ) ≤ ‖zvec n‖ ^ 2 := by rw [hnorm2]; exact_mod_cast hS2
    set k : ℤ := ⌊s + 1 / 2⌋
    refine ⟨B0, h0, smulE k e, ?_⟩
    rw [inner_cen_zvec, pair_smulE k e n he]
    simp only [B0, zero_mul, add_zero, Int.cast_zero, zero_div, zero_add, hr]
    have hk1 : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le _
    have hk2 : s + 1 / 2 < k + 1 := Int.lt_floor_add_one _
    have habs : |s - k| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have : (1 / 2 : ℝ) < 0.4999 * ‖zvec n‖ := by
      nlinarith [norm_nonneg (zvec n)]
    linarith
  · -- σ odd: heights ½ℤ
    set k : ℤ := ⌊2 * s + 1 / 2⌋
    have hk1 : (k : ℝ) ≤ 2 * s + 1 / 2 := Int.floor_le _
    have hk2 : 2 * s + 1 / 2 < k + 1 := Int.lt_floor_add_one _
    have habs : |s - (k : ℝ) / 2| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have hq : (1 / 4 : ℝ) < 0.4999 * ‖zvec n‖ := by linarith
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨a, ha⟩ : ∃ a, k = 2 * a := ⟨k / 2, by omega⟩
      refine ⟨B0, h0, smulE a e, ?_⟩
      rw [inner_cen_zvec, pair_smulE a e n he]
      simp only [B0, zero_mul, add_zero, Int.cast_zero, zero_div, zero_add, hr]
      have : (a : ℝ) = (k : ℝ) / 2 := by rw [ha]; push_cast; ring
      rw [this]; linarith
    · obtain ⟨a, ha⟩ : ∃ a, k = σ + 2 * a := ⟨(k - σ) / 2, by omega⟩
      refine ⟨B1, h1, smulE a e, ?_⟩
      rw [inner_cen_zvec, pair_smulE a e n he]
      simp only [B1, hr]
      have : (((48 * n 0 + 48 * n 1 + 48 * n 2 + 48 * n 3 : ℤ) : ℝ) / 96 + (a : ℝ))
          = (k : ℝ) / 2 := by
        rw [ha]; simp only [σ]; push_cast; ring
      rw [this]; linarith

/-- **The skeleton blocks every line of integer rank ≤ 1.** -/
theorem skel_rank_le_one {B : List Ball} (h0 : B0 ∈ B) (h1 : B1 ∈ B) {v : E} (hv : v ≠ 0)
    (hr : IntRankLeOne v) (q : E) :
    ∃ x ∈ Config 96 B, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 := by
  by_cases hex : ∃ m : Fin 4 → ℤ, m ≠ 0 ∧ (∑ i, (m i : ℝ) * v i) = 0
  · obtain ⟨m, hm0, hmv⟩ := hex
    obtain ⟨g, n, e, hg, hgn, he⟩ := exists_prim m hm0
    have hzm : zvec m = (g : ℝ) • zvec n := by
      ext i; simp [hgn i]
    have hmv' : ⟪zvec m, v⟫ = 0 := by rw [inner_eq_sum]; simpa using hmv
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have hperp : ⟪zvec n, v⟫ = 0 := by
      rw [hzm, real_inner_smul_left] at hmv'
      exact (mul_eq_zero.1 hmv').resolve_left hgR
    have hn0 : n ≠ 0 := by
      rintro rfl; apply hm0; funext i; simp [hgn i]
    have hzn : zvec n ≠ 0 := by
      intro h; apply hn0; funext i
      have := congrArg (fun x : E => x i) h
      simpa using this
    exact line_meets_hyper hv hr hzn hperp (skel_cover h0 h1 hn0 he) q
  · push_neg at hex
    have hirr : ∀ m : Fin 4 → ℤ, (∑ i, (m i : ℝ) * v i) = 0 → m = 0 := by
      intro m hm; by_contra h; exact hex m h hm
    exact line_meets_irrational h0 (by norm_num [B0]) hirr q

end

end Horizon.D4
