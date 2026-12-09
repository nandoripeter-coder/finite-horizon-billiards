/- GENERATED: disjointness of the Q4 7-ball table (LatEq7) in the G metric. -/
import Horizon.LatDisjoint
import Horizon.LatEq7.Data

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Horizon.LatEq7

open Horizon

/-- The lower bound `½ ‖w‖² ≤ Q w`: `Q w − ½‖w‖² = Σ d_k ℓ_k(w)²` with positive pivots `d_k` (LDLᵀ of `G − ½ I`). -/
theorem sos (w : E) : ((1 : Int) : ℝ) / ((2 : Int) : ℝ) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) ≤ qG Gi sG w := by
  have key : qG Gi sG w - (1/2 : ℝ) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) = (1011/2000:ℝ) * ((1:ℝ) * w 0 + (-482/1011:ℝ) * w 1 + (-250/1011:ℝ) * w 2)^2 + (52964/126375:ℝ) * ((1:ℝ) * w 1 + (-495581/847424:ℝ) * w 2)^2 + (690238061/1694848000:ℝ) * ((1:ℝ) * w 2)^2 := by
    simp only [qG, Gi, sG]; push_cast; ring
  have hnn : (0:ℝ) ≤ (1011/2000:ℝ) * ((1:ℝ) * w 0 + (-482/1011:ℝ) * w 1 + (-250/1011:ℝ) * w 2)^2 + (52964/126375:ℝ) * ((1:ℝ) * w 1 + (-495581/847424:ℝ) * w 2)^2 + (690238061/1694848000:ℝ) * ((1:ℝ) * w 2)^2 := by positivity
  push_cast
  linarith [key, hnn]

theorem cells_ok : ballsL.all (inCell Dl) = true := by decide
theorem pos_ok : ballsL.all posOk = true := by decide
theorem rad_ok : ballsL.all (fun b1 => ballsL.all (fun b2 => radOkG 1 2 b1 b2)) = true := by decide
theorem disj_ok : disjointOkG Gi sG Dl ballsL = true := by decide

/-- **The 7 balls and all their ℤ³-translates are pairwise disjoint in the G metric.** -/
theorem config_disjointG {b1 b2 : Ball} (h1 : b1 ∈ ballsL) (h2 : b2 ∈ ballsL) (n : V3)
    (hne : ¬ (b1.c = b2.c ∧ n = ⟨0, 0, 0⟩)) :
    ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2 < qG Gi sG ((Dl : ℝ)⁻¹ • (sep Dl b1 b2 n).toE) :=
  disjointG_sound (by decide) (by decide) (by decide) (by decide) sos cells_ok pos_ok rad_ok disj_ok h1 h2 n hne

end Horizon.LatEq7
