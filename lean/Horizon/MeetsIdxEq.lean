/-
  The first of the three hypotheses `every_line_blocked_Z3` needs, at the equal-radius
  configuration: the certificate covers every direction of the index set.

  This is pure repackaging.  `FullEq.checkAll_full` is the Bool fact, `Geometry.line_blocked` is
  the generic layer-3 lemma, and `MeetsIdx` is the shape the trichotomy consumes.
-/
import Horizon.EveryLineZ3
import Horizon.EqualFull

namespace Horizon

noncomputable section

/-- `MeetsIdx` at the equal-radius configuration, from the certificate. -/
theorem meetsIdx_eq : MeetsIdx Deq ballsEq dirsFull := by
  intro d hd q
  have h : checkDir Deq ballsEq d = true := by
    have := checkAll_full
    simp only [checkAll] at this
    exact List.all_eq_true.mp this d hd
  exact line_blocked (by decide) ballsEq_pos h q

#print axioms meetsIdx_eq

end

end Horizon
