/-
  **The 981-ball table, unconditionally.**  `Table.finite_horizon` assumed `ReductionRest`; the skeleton
  part of Stage C (`Skel8.rational_blocked`, `Plane.reductionRest_of_rational`) discharges it.
-/
import Horizon.D4.T981.Table
import Horizon.D4.Skel8.Main
import Horizon.D4.Plane

namespace Horizon.D4.T981
open Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem skel_eq : skel = Skel8.balls := by rfl

/-- Each open direction of the skeleton is (up to sign) one of the 72 certified directions. -/
def openCovered : Bool :=
  Skel8.opens.all fun o => dirs.any fun d => d.p == o.p || d.p == V4.smul (-1) o.p

theorem openCovered_true : openCovered = true := by decide +kernel

theorem reductionRest : ReductionRest D skel dirs := by
  apply reductionRest_of_rational
  intro P hP hnp q
  rw [skel_eq]
  refine Skel8.rational_blocked hP (fun o ho c hc => ?_) q
  have h := List.all_eq_true.1 openCovered_true o ho
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨d, hd, hdo | hdo⟩ := h
  · exact hnp d hd c (by rw [hc, hdo])
  · exact hnp d hd (-c) (by rw [hc, hdo, toE_smul]; simp [smul_smul])

/-- **Every line of ℝ⁴ meets an open ball of the 981-ball table, and the balls are disjoint.** -/
theorem finite_horizon_981 :
    (∀ x ∈ Config D balls, ∀ y ∈ Config D balls, x ≠ y → x.2 + y.2 < dist x.1 y.1)
    ∧ ∀ q v : E, v ≠ 0 → ∃ x ∈ Config D balls, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 :=
  finite_horizon reductionRest

#print axioms finite_horizon_981

end

end Horizon.D4.T981
