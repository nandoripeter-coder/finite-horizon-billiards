/-
  d = 4: disjointness of the ℤ⁴-periodic configuration, in integers.

  For two balls the nearest pair of translates is found coordinate by coordinate: with
  `d = c₁ − c₂` (centres over `D`) and `d' = d mod D ∈ [0, D)`, every integer shift gives
  `|d + D N| ≥ min(d', D − d') =: m`, so `|centre₁ + n₁ − centre₂ − n₂|² ≥ Σ m_k² / D²`.  One integer
  inequality per unordered pair therefore separates ALL translates:

      (rn₁ rd₂ + rn₂ rd₁)² D²  <  (Σ m_k²) (rd₁ rd₂)².

  Translates of one ball are separated by `2 rn < rd` (radius below 1/2, shifts of length ≥ 1).

  The pairs are checked row by row (`rowsOk`), so the ≈ 4.8·10⁵ pair checks of a 984-ball table can
  be cut into chunks of rows, each its own `decide +kernel` (`rowsOk_add`).
-/

import Horizon.D4.Sound
import Horizon.D4.DisjCheck

namespace Horizon.D4

theorem rowsOk_add (D : Int) (balls : List Ball) (i n k : Nat) :
    rowsOk D balls i (n + k) = (rowsOk D balls i n && rowsOk D balls (i + n) k) := by
  induction n generalizing i with
  | zero => simp [rowsOk]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [rowsOk, ih (i + 1), Bool.and_assoc]
    rw [show i + 1 + n = i + (n + 1) by omega]

theorem rowsOk_of {D : Int} {balls : List Ball} {i n k : Nat} (h1 : rowsOk D balls i n = true)
    (h2 : rowsOk D balls (i + n) k = true) : rowsOk D balls i (n + k) = true := by
  rw [rowsOk_add, h1, h2]; rfl

/-- A row check gives the pair check for every later index. -/
theorem sepOk_of_rowsOk {D : Int} {balls : List Ball} {i n : Nat}
    (h : rowsOk D balls i n = true) {a b : Nat} (hia : i ≤ a) (han : a < i + n) (hab : a < b)
    (hb : b < balls.length) :
    sepOk D (balls[a]'(by omega)) (balls[b]) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [rowsOk, Bool.and_eq_true] at h
    obtain ⟨hrow, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le hia with rfl | hlt
    · rw [List.getElem?_eq_getElem (by omega)] at hrow
      simp only [rowOk, List.all_eq_true] at hrow
      apply hrow
      rw [List.mem_iff_getElem]
      exact ⟨b - (i + 1), by simp; omega, by simp; congr 1; omega⟩
    · exact ih hrest (by omega) (by omega)

noncomputable section
open scoped RealInnerProductSpace

/-- `|d + D N| ≥ minImg D d` for every integer shift. -/
lemma minImg_le (D : Int) (hD : 0 < D) (a N : Int) : minImg D a ≤ |a + D * N| := by
  have h0 : 0 ≤ modD a D := by
    unfold modD; exact Int.emod_nonneg _ hD.ne'
  have h1 : modD a D < D := by
    unfold modD; exact Int.emod_lt_of_pos _ hD
  have hmod : modD a D = a % D := by
    unfold modD; rw [← Int.emod_eq_add_self_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]
  have hm : ∃ q, a = modD a D + D * q := ⟨a / D, by rw [hmod, Int.emod_add_mul_ediv]⟩
  obtain ⟨q, hq⟩ := hm
  set r := modD a D
  have : a + D * N = r + D * (q + N) := by rw [hq]; ring
  rw [this]
  unfold minImg
  set k := q + N
  rcases lt_trichotomy k 0 with hk | hk | hk
  · -- r + D k ≤ r − D < 0
    have : r + D * k ≤ r - D := by nlinarith
    rw [abs_of_neg (by linarith)]
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [hk, mul_zero, add_zero, abs_of_nonneg h0]; exact min_le_left _ _
  · have : D ≤ D * k := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (min_le_left _ _) (by linarith)

lemma minImg_nonneg (D : Int) (hD : 0 < D) (a : Int) : 0 ≤ minImg D a := by
  unfold minImg modD
  have h0 := Int.emod_nonneg (a % D + D) hD.ne'
  have h1 := Int.emod_lt_of_pos (a % D + D) hD
  exact le_min h0 (by linarith)

/-- The squared distance between two translated centres, in coordinates. -/
lemma dist_cen_sq (D : Int) (hD : 0 < D) (b1 b2 : Ball) (n1 n2 : V4) :
    dist (cen D b1 n1) (cen D b2 n2) ^ 2
      = ((((b1.c.a - b2.c.a) + D * (n1.a - n2.a) : Int) : ℝ) ^ 2
        + ((((b1.c.b - b2.c.b) + D * (n1.b - n2.b) : Int) : ℝ)) ^ 2
        + ((((b1.c.c - b2.c.c) + D * (n1.c - n2.c) : Int) : ℝ)) ^ 2
        + ((((b1.c.d - b2.c.d) + D * (n1.d - n2.d) : Int) : ℝ)) ^ 2) / (D : ℝ) ^ 2 := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs]
  simp [cen, V4.toE]
  field_simp
  push_cast
  ring

/-- **Two different balls**: all translates are separated. -/
lemma dist_gt_of_sepOk {D : Int} (hD : 0 < D) {b1 b2 : Ball}
    (hr1 : 0 < b1.rd) (hr2 : 0 < b2.rd) (h : sepOk D b1 b2 = true) (n1 n2 : V4) :
    (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd < dist (cen D b1 n1) (cen D b2 n2) := by
  simp only [sepOk, decide_eq_true_eq] at h
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hr1' : (0 : ℝ) < b1.rd := by exact_mod_cast hr1
  have hr2' : (0 : ℝ) < b2.rd := by exact_mod_cast hr2
  -- each coordinate is at least its minimum image
  have hk : ∀ (u v N : Int), ((minImg D (u - v) : Int) : ℝ) ^ 2 ≤ (((u - v) + D * N : Int) : ℝ) ^ 2 := by
    intro u v N
    have h1 := minImg_le D hD (u - v) N
    have h2 := minImg_nonneg D hD (u - v)
    have : ((minImg D (u - v)) : ℝ) ≤ |(((u - v) + D * N : Int) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ minImg D (u - v) := by exact_mod_cast h2
    calc ((minImg D (u - v) : Int) : ℝ) ^ 2 ≤ |(((u - v) + D * N : Int) : ℝ)| ^ 2 :=
          pow_le_pow_left₀ h2' this 2
      _ = _ := sq_abs _
  have hsum := add_le_add (add_le_add (add_le_add (hk b1.c.a b2.c.a (n1.a - n2.a))
    (hk b1.c.b b2.c.b (n1.b - n2.b))) (hk b1.c.c b2.c.c (n1.c - n2.c))) (hk b1.c.d b2.c.d (n1.d - n2.d))
  have hdist := dist_cen_sq D hD b1 b2 n1 n2
  -- the integer test, over the reals
  set M : ℝ := ((minImg D (b1.c.a - b2.c.a) : Int) : ℝ) ^ 2 + ((minImg D (b1.c.b - b2.c.b) : Int) : ℝ) ^ 2
    + ((minImg D (b1.c.c - b2.c.c) : Int) : ℝ) ^ 2 + ((minImg D (b1.c.d - b2.c.d) : Int) : ℝ) ^ 2
  have hR : ((b1.rn : ℝ) * b2.rd + b2.rn * b1.rd) ^ 2 * (D : ℝ) ^ 2 < M * ((b1.rd : ℝ) * b2.rd) ^ 2 := by
    have h' := (Int.cast_lt (R := ℝ)).2 h
    push_cast at h'
    simp only [M]
    linarith [h']
  have hpos : 0 ≤ (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd ∨ True := Or.inr trivial
  -- (r1 + r2)² < M / D² ≤ dist²
  have hlt : ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2 < dist (cen D b1 n1) (cen D b2 n2) ^ 2 := by
    rw [hdist]
    have e : (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd = ((b1.rn : ℝ) * b2.rd + b2.rn * b1.rd) / (b1.rd * b2.rd) := by
      field_simp
    rw [e, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc ((b1.rn : ℝ) * b2.rd + b2.rn * b1.rd) ^ 2 * (D : ℝ) ^ 2 < M * ((b1.rd : ℝ) * b2.rd) ^ 2 := hR
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa [M] using hsum
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hlt

/-- **One ball against its own translates**: shifts have length ≥ 1 > 2r. -/
lemma dist_gt_self {D : Int} (hD : 0 < D) {b : Ball} (hrd : 0 < b.rd) (h2 : 2 * b.rn < b.rd)
    {n1 n2 : V4} (hne : n1 ≠ n2) :
    (b.rn : ℝ) / b.rd + (b.rn : ℝ) / b.rd < dist (cen D b n1) (cen D b n2) := by
  have hd := dist_cen_sq D hD b b n1 n2
  simp only [sub_self, zero_add] at hd
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hrd' : (0 : ℝ) < b.rd := by exact_mod_cast hrd
  -- some coordinate of n1 − n2 is a nonzero integer, so dist² ≥ 1
  have hone : (1 : ℝ) ≤ dist (cen D b n1) (cen D b n2) ^ 2 := by
    rw [hd, le_div_iff₀ (by positivity)]
    have key : ∀ x : Int, x ≠ 0 → (D : ℝ) ^ 2 ≤ ((D * x : Int) : ℝ) ^ 2 := by
      intro x hx
      have : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by
        have : (1 : Int) ≤ x * x := by nlinarith [Int.one_le_abs hx, abs_mul_abs_self x]
        exact_mod_cast (by nlinarith : (1 : Int) ≤ x ^ 2)
      push_cast; nlinarith
    have nn : ∀ x : Int, (0 : ℝ) ≤ ((D * x : Int) : ℝ) ^ 2 := fun x => sq_nonneg _
    by_cases ha : n1.a - n2.a = 0
    · by_cases hb : n1.b - n2.b = 0
      · by_cases hc : n1.c - n2.c = 0
        · by_cases hdd : n1.d - n2.d = 0
          · exfalso; apply hne
            cases n1; cases n2; simp_all; omega
          · nlinarith [key _ hdd, nn (n1.a - n2.a), nn (n1.b - n2.b), nn (n1.c - n2.c)]
        · nlinarith [key _ hc, nn (n1.a - n2.a), nn (n1.b - n2.b), nn (n1.d - n2.d)]
      · nlinarith [key _ hb, nn (n1.a - n2.a), nn (n1.c - n2.c), nn (n1.d - n2.d)]
    · nlinarith [key _ ha, nn (n1.b - n2.b), nn (n1.c - n2.c), nn (n1.d - n2.d)]
  have hr : (b.rn : ℝ) / b.rd + (b.rn : ℝ) / b.rd < 1 := by
    rw [← two_mul, mul_div_assoc', div_lt_one hrd']; exact_mod_cast h2
  have h1 : (1 : ℝ) ≤ dist (cen D b n1) (cen D b n2) := by
    nlinarith [dist_nonneg (x := cen D b n1) (y := cen D b n2)]
  linarith

/-- **Disjointness.**  Distinct members of the configuration are separated by more than the sum
of their radii, so the open balls are pairwise disjoint. -/
theorem config_disjoint {D : Int} (hD : 0 < D) {balls : List Ball}
    (hsmall : smallOk balls = true) (hrows : rowsOk D balls 0 balls.length = true)
    {x y : E × ℝ} (hx : x ∈ Config D balls) (hy : y ∈ Config D balls) (hne : x ≠ y) :
    x.2 + y.2 < dist x.1 y.1 := by
  obtain ⟨b1, hb1, n1, rfl⟩ := hx
  obtain ⟨b2, hb2, n2, rfl⟩ := hy
  simp only [smallOk, List.all_eq_true, decide_eq_true_eq] at hsmall
  obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.1 hb1
  obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.1 hb2
  rcases lt_trichotomy i1 i2 with h | h | h
  · exact dist_gt_of_sepOk hD (hsmall _ hb1).1 (hsmall _ hb2).1
      (sepOk_of_rowsOk hrows (Nat.zero_le _) (by omega) h hi2) n1 n2
  · subst h
    have hn : n1 ≠ n2 := fun e => hne (by rw [e])
    exact dist_gt_self hD (hsmall _ hb1).1 (hsmall _ hb1).2.2 hn
  · rw [dist_comm, add_comm]
    exact dist_gt_of_sepOk hD (hsmall _ hb2).1 (hsmall _ hb1).1
      (sepOk_of_rowsOk hrows (Nat.zero_le _) (by omega) h hi1) n2 n1

end

end Horizon.D4
