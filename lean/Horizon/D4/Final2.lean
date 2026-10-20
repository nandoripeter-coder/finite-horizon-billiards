/-
  d = 4: the reduction with the integer-rank ≤ 1 cases discharged.

  `SkeletonReduction` (Final.lean) asked for every line not parallel to a certified direction.  The
  lines whose direction has integer rank ≤ 1 are now proved (`skel_rank_le_one`); what is left,
  `ReductionRest`, concerns only directions with at least two independent integer normals (lines
  dense in a rational plane, and rational directions) that are not certified.
-/

import Horizon.D4.SkelHyper

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

/-- **What is left of the reduction**: directions of integer rank ≥ 2, not certified. -/
def ReductionRest (D : Int) (skel : List Ball) (dirs : List Dir) : Prop :=
  ∀ q v : E, v ≠ 0 → ¬ IntRankLeOne v → (∀ d ∈ dirs, ∀ c : ℝ, v ≠ c • d.p.toE) →
    ∃ x ∈ Config D skel, ∃ t : ℝ, dist (q + t • v) x.1 < x.2

theorem skeletonReduction_of {skel : List Ball} {dirs : List Dir} (h0 : B0 ∈ skel)
    (h1 : B1 ∈ skel) (hrest : ReductionRest 96 skel dirs) : SkeletonReduction 96 skel dirs := by
  intro q v hv hnp
  by_cases hr : IntRankLeOne v
  · exact skel_rank_le_one h0 h1 hv hr q
  · exact hrest q v hv hr hnp

end

end Horizon.D4
