/-
  An EQUAL-radius configuration in T^3, partially verified.

  `Data.lean`/`DataSym.lean` carry the UNEQUAL-radius configurations, for which the whole of
  `finite_horizon` is proved.  This file carries a configuration of 320 balls all of the SAME
  radius 759/10000, centres over the common denominator 300, found by random sequential
  adsorption followed by compaction (an earlier stage of this work, not in the paper).

  WHAT IS PROVED HERE, and what is not.

  Proved, in the kernel:
    * `config_disjointEq` -- the 320 balls and all their Z^3-translates are pairwise disjoint;
    * `dirsEq_blocked`    -- for each of the 49 primitive directions with |p| <= 3, NO line of
                             that direction is free.

  NOT proved, and not provable from this data: that every OTHER direction is blocked.  Floating
  point says the configuration is feasible -- RATIO = 0.896482 over the complete A' set for the
  pre-rationalisation configuration, confirmed by a second independent verifier -- but the exact
  index set P(rho) here has 210939 directions, at ~300 leaves each, so the remaining ones are not
  emittable as a Lean certificate under `Check.lean`'s design.  See the note for why: the
  index-set cap is |n| <= CT/rho, and equal balls have no large-radius sub-family to keep rho big,
  which is exactly what makes the unequal-radius certificate 49 directions instead of 210939.

  So this file is the equal-radius analogue of `configuration_certified`, not of
  `finite_horizon`.  The gap is stated, not hidden.
-/
import Horizon.Geometry
import Horizon.Disjoint
import Horizon.VerifyEq

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

-- the ball list is 320 long and every `decide` over it recurses once per entry
set_option maxRecDepth 40000

theorem checkAll_okEq : checkAll Deq ballsEq dirsEq = true := by
  simp only [checkAll, dirsEq, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact all_okEq

theorem ballsEq_pos : ∀ bl ∈ ballsEq, 0 < bl.rn ∧ 0 < bl.rd := by decide

theorem cells_okEq : ballsEq.all (inCell Deq) = true := by decide

theorem small_okEq : ballsEq.all smallR = true := by decide

set_option maxHeartbeats 4000000 in
/-- 320^2 = 102400 centre comparisons. -/
theorem centres_okEq : centresOk ballsEq = true := by decide

/-- **The 320 equal balls are pairwise disjoint**, they and all their `ℤ³`-translates. -/
theorem config_disjointEq {x y : E × ℝ} (hx : x ∈ Config Deq ballsEq)
    (hy : y ∈ Config Deq ballsEq) (hne : x ≠ y) : x.2 + y.2 < dist x.1 y.1 := by
  obtain ⟨b1, hb1, N1, rfl⟩ := hx
  obtain ⟨b2, hb2, N2, rfl⟩ := hy
  refine disjoint_sound (by decide) cells_okEq small_okEq disjoint_okEq hb1 hb2 N1 N2 ?_
  rintro ⟨hc, hN⟩
  refine hne ?_
  have hr := List.all_eq_true.mp
    (List.all_eq_true.mp (by simpa only [centresOk] using centres_okEq) b1 hb1) b2 hb2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with h | ⟨hn, hd⟩
  · exact absurd hc h
  · rw [hc, hN, hn, hd]

/-- **No free line in any of the 49 certified directions.** -/
theorem dirsEq_blocked {d : Dir} (hd : d ∈ dirsEq) (q : E) :
    ¬ FreeLine (Config Deq ballsEq) q d.p.toE :=
  no_free_line_of_checkAll (by decide) ballsEq_pos checkAll_okEq hd q

/-- The equal-radius statement, both halves, with the second one restricted to `dirsEq`. -/
theorem equal_radius_certified :
    (∀ x ∈ Config Deq ballsEq, ∀ y ∈ Config Deq ballsEq, x ≠ y → x.2 + y.2 < dist x.1 y.1)
    ∧ (∀ d ∈ dirsEq, ∀ q : E, ¬ FreeLine (Config Deq ballsEq) q d.p.toE) :=
  ⟨fun _ hx _ hy hne => config_disjointEq hx hy hne, fun _ hd q => dirsEq_blocked hd q⟩

#print axioms equal_radius_certified

example : ballsEq.length = 320 := by decide
example : dirsEq.length = 49 := by decide
/-- Every ball has the same radius: this is the equal-radius configuration. -/
example : ballsEq.all (fun b => b.rn == 759 && b.rd == 10000) = true := by decide

end

end Horizon
