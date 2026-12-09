/-
  The equal-radius configuration, over the WHOLE exact index set.

  `Equal.lean` proves the same two things for the 49 directions with |p| <= 3.  This file does it
  for all 225709 directions of `P(rho)` -- the exact index set of Corollary 4.3 computed for this
  configuration by `code/enumerate_exact.py`, certified in `Fraction` arithmetic by
  `code/certify.py`, and emitted by `code/emit_full.py` with Gauss-reduced bases.

  WHAT THIS IS, PRECISELY.

  Proved here:
    * the 320 balls of radius 759/10000 and all their Z^3-translates are pairwise disjoint;
    * for every direction of `dirsFull`, NO line of that direction is free.

  NOT proved here, and this is the whole remaining gap: that `dirsFull` is *all* the directions
  that matter.  That is Corollary 4.3, and formalising it needs two things this development does
  not have --- Lemma G (the `|p| <= cap(G_n)` bound, which has no analogue anywhere in the
  unequal-radius proof because Theorem A' over FCC covered everything outside its 49 directions),
  and Theorem A' restated over Z^3 instead of the FCC lattice.

  So this is a stronger `configuration_certified`, not `finite_horizon`.  The unequal-radius
  results in `Reduction.lean` and `Symmetric.lean` remain the only complete ones.
-/
import Horizon.Equal
import Horizon.FullEq

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

set_option maxRecDepth 400000

/-- **No free line in any of the 225709 directions of the exact index set.** -/
theorem dirsFull_blocked {d : Dir} (hd : d ∈ dirsFull) (q : E) :
    ¬ FreeLine (Config Deq ballsEq) q d.p.toE :=
  no_free_line_of_checkAll (by decide) ballsEq_pos checkAll_full hd q

/-- Both halves, over the whole index set. -/
theorem equal_radius_certified_full :
    (∀ x ∈ Config Deq ballsEq, ∀ y ∈ Config Deq ballsEq, x ≠ y → x.2 + y.2 < dist x.1 y.1)
    ∧ (∀ d ∈ dirsFull, ∀ q : E, ¬ FreeLine (Config Deq ballsEq) q d.p.toE) :=
  ⟨fun _ hx _ hy hne => config_disjointEq hx hy hne, fun _ hd q => dirsFull_blocked hd q⟩

#print axioms equal_radius_certified_full

end

end Horizon
