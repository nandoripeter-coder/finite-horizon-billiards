/-
  GAP 1: joining the two regimes of `cover_line` for equal radii.

  `CoverEq.lean` proves the easy regime (`|n| > 1/(2r)`, one ball plus rounding).  `Dense.lean`
  verifies the table for the 517 short normals.  This file turns the table into the real-number
  statement and joins the two.

  The archimedean step, in full.  Given `s : ℝ` and a short `n`:
    * put `K = round (s * 300)`, so `|s - K/300| ≤ 1/600`;
    * write `K = k + q*300` with `k ∈ [0,300)`;
    * the table gives `j, m` with `d = |k - ⟪c_j,n⟫ + m*300|` small;
    * take `N₀` with `⟪N₀,n⟫ = q - m`, which exists by Bezout since `n` is primitive;
    * then the achievable height `t = ⟪c_j,n⟫/300 + (q - m)` has `|s - t| ≤ (2d+1)/600 < r|n|`,
      the last step being exactly what `dense_ok` checks.
-/
import Horizon.Dense
import Horizon.CoverEq

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- The distance from `s` to the height witnessed by a table entry, bounded by the entry's own
integer certificate.  This is the only place the table meets `ℝ`. -/
theorem dist_to_height {n : V3} {b : Ball} {m q : Int} {s : ℝ} {K : Int}
    (hK : |s - (K : ℝ) / (Deq : ℝ)| ≤ 1 / (2 * (Deq : ℝ)))
    (hD : (0 : ℝ) < (Deq : ℝ))
    (N₀ : V3) (hN₀ : dot N₀ n = q - m) :
    |s - ⟪(Deq : ℝ)⁻¹ • b.c.toE + N₀.toE, n.toE⟫|
      ≤ 1 / (2 * (Deq : ℝ)) + |((K - q * Deq : Int) : ℝ) - (dot b.c n : ℝ) + (m : ℝ) * Deq|
          / (Deq : ℝ) := by
  have hcen : ⟪(Deq : ℝ)⁻¹ • b.c.toE + N₀.toE, n.toE⟫
      = (dot b.c n : ℝ) / Deq + ((q - m : Int) : ℝ) := by
    rw [inner_centreEq, hN₀]
  rw [hcen]
  have key : s - ((dot b.c n : ℝ) / Deq + ((q - m : Int) : ℝ))
      = (s - (K : ℝ) / Deq)
        + (((K - q * Deq : Int) : ℝ) - (dot b.c n : ℝ) + (m : ℝ) * Deq) / Deq := by
    field_simp
    push_cast
    ring
  rw [key]
  refine le_trans (abs_add_le _ _) ?_
  gcongr
  rw [abs_div, abs_of_pos hD]

end

end Horizon
