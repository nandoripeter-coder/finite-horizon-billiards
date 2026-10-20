/-
  **Lower bounds for finite-horizon tables of balls on ℝ³/ℤ³.**

  * `fewest_balls_any_radii`  : a table of at most 3 balls (any radii, translates pairwise disjoint)
                                 always has a free line — every finite-horizon table needs ≥ 4 balls;
  * `fewest_balls_equal_radii`: a table of at most 4 balls of one common radius always has a free
                                 line — every equal-radius finite-horizon table needs ≥ 5 balls.

  A table is m centres `c i ∈ ℝ³` and radii; its balls are the open balls `B(c i + n, ρ i)`, n ∈ ℤ³.
  Disjointness of all translates: `ρ i + ρ j ≤ dist (c i) (c j + n)` whenever `(i, n) ≠ (j, 0)`.
  A free line `q + t v` (v ≠ 0) keeps distance ≥ ρ i from every centre `c i + n`, i.e. meets no ball.
-/
import Horizon.LBEq5.Main
import Horizon.LB4.Main

namespace Horizon.LowerBounds

open Horizon

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- an integer vector as a point of ℝ³ -/
noncomputable def zE (n : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun k => (n k : ℝ))

theorem fewest_balls_any_radii (m : ℕ) (hm : m ≤ 3) (c : Fin m → E3) (ρ : Fin m → ℝ)
    (hpos : ∀ i, 0 < ρ i)
    (hdisj : ∀ (i j : Fin m) (n : Fin 3 → ℤ), (i ≠ j ∨ n ≠ 0) → ρ i + ρ j ≤ dist (c i) (c j + zE n)) :
    ∃ q v : E3, v ≠ 0 ∧ ∀ (i : Fin m) (n : Fin 3 → ℤ) (t : ℝ), ρ i ≤ dist (q + t • v) (c i + zE n) := by
  classical
  let c3 : Fin 3 → E3 := fun i => if h : i.val < m then c ⟨i.val, h⟩ else 0
  let ρ3 : Fin 3 → ℝ := fun i => if h : i.val < m then ρ ⟨i.val, h⟩ else 0
  have hpos3 : ∀ i, 0 ≤ ρ3 i := by
    intro i; simp only [ρ3]; split_ifs
    · exact (hpos _).le
    · exact le_rfl
  have hdisj3 : ∀ (i j : Fin 3) (n : Fin 3 → ℤ), (i ≠ j ∨ n ≠ 0) → 0 < ρ3 i → 0 < ρ3 j →
      ρ3 i + ρ3 j ≤ dist (c3 i) (c3 j + LB4.zE n) := by
    intro i j n hne hi hj
    by_cases hi' : i.val < m
    · by_cases hj' : j.val < m
      · simp only [ρ3, c3, hi', hj', dif_pos]
        apply hdisj ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ n
        rcases hne with h | h
        · left; intro e; apply h; ext; simpa using congrArg Fin.val e
        · right; exact h
      · simp [ρ3, hj'] at hj
    · simp [ρ3, hi'] at hi
  obtain ⟨q, v, hv, hfree⟩ := LB4.three_balls_free_line c3 ρ3 hpos3 hdisj3
  refine ⟨q, v, hv, fun i n t => ?_⟩
  have hi : i.val < 3 := lt_of_lt_of_le i.2 hm
  have := hfree ⟨i.val, hi⟩ n t
  rw [show LB4.zE n = zE n from rfl] at this
  simpa [ρ3, c3, i.2] using this

theorem fewest_balls_equal_radii (m : ℕ) (hm : m ≤ 4) (c : Fin m → E3) (r : ℝ) (hr : 0 < r)
    (hdisj : ∀ (i j : Fin m) (n : Fin 3 → ℤ), (i ≠ j ∨ n ≠ 0) → 2 * r ≤ dist (c i) (c j + zE n)) :
    ∃ q v : E3, v ≠ 0 ∧ ∀ (i : Fin m) (n : Fin 3 → ℤ) (t : ℝ), r ≤ dist (q + t • v) (c i + zE n) := by
  rcases Nat.lt_or_ge m 4 with h | h
  · exact fewest_balls_any_radii m (by omega) c (fun _ => r) (fun _ => hr)
      (fun i j n hne => by have := hdisj i j n hne; linarith)
  · obtain rfl : m = 4 := le_antisymm hm h
    exact LBEq5.four_equal_balls_free_line c r hr.le (fun i j hij n => hdisj i j n (Or.inl hij))

end Horizon.LowerBounds
