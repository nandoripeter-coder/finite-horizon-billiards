/-
  Layer 3, capstone, for the 19-ball table of `Data.lean` (an earlier configuration, not in the paper; the
  3-D development grew out of its verification): the actual configuration, the actual 49 directions.

  `Geometry.lean` proves `line_blocked` for an arbitrary certificate that passes `checkDir`.
  This file instantiates it at the data of `Data.lean` and the kernel checks of `Verify.lean`,
  giving the statement

      for each of the 49 directions of the index set, no line of that direction in R^3 is free.

  That those 49 directions are enough -- every other line is blocked for a simpler reason -- is
  `Reduction.lean`.
-/

import Horizon.Geometry
import Horizon.Verify
import Horizon.Disjoint

namespace Horizon

noncomputable section

/-- `checkAll` over the 49 directions, assembled from `all_ok`.  The `simp only` unfolds the list
and leaves exactly the conjunction `all_ok` proves, so the kernel does **not** re-evaluate the
3112 leaf checks -- this file costs seconds, not a second 66. -/
theorem checkAll_ok : checkAll D balls dirs = true := by
  simp only [checkAll, dirs, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact all_ok

/-- The radii of the configuration are positive.  (48 balls, decided.) -/
theorem balls_pos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd := by decide

/-- **The verified statement, explicit form.**  For every direction of the index set and every
point of `ℝ³`, the line through that point in that direction meets a ball of the configuration:
the ball `bl`, its integer translate `N` and the parameter `t` are all produced. -/
theorem dirs_meet {d : Dir} (hd : d ∈ dirs) (q : E) :
    ∃ bl ∈ balls, ∃ (N : V3) (t : ℝ),
      dist (q + t • d.p.toE) ((D : ℝ)⁻¹ • bl.c.toE + N.toE) < (bl.rn : ℝ) / bl.rd := by
  have h : checkDir D balls d = true := by
    have := checkAll_ok
    simp only [checkAll] at this
    exact List.all_eq_true.mp this d hd
  exact line_blocked (by decide) balls_pos h q

/-- No free line of a certified direction. -/
theorem dirs_blocked {d : Dir} (hd : d ∈ dirs) (q : E) :
    ¬ FreeLine (Config D balls) q d.p.toE :=
  no_free_line_of_checkAll (by decide) balls_pos checkAll_ok hd q

/-- **The certified configuration**, both halves in one statement: the scatterers are pairwise
disjoint, and for each of the 49 directions of the index set no line of that direction is free.
(That these directions are enough is `Reduction.lean`.) -/
theorem configuration_certified :
    (∀ x ∈ Config D balls, ∀ y ∈ Config D balls, x ≠ y → x.2 + y.2 < dist x.1 y.1)
    ∧ (∀ d ∈ dirs, ∀ q : E, ¬ FreeLine (Config D balls) q d.p.toE) :=
  ⟨fun _ hx _ hy hne => config_disjoint hx hy hne, fun _ hd q => dirs_blocked hd q⟩

-- The trusted base of layer 3.  `sorryAx` must not appear, nor `Lean.ofReduceBool`.
#print axioms dirs_blocked
#print axioms dirs_meet
#print axioms configuration_certified

/-! ### Negative controls

A vacuous theorem compiles as readily as a true one, so each hypothesis is shown load-bearing. -/

-- (a) The certificate hypothesis is load-bearing: drop it and the conclusion is false, since
--     with no balls at all every line is free.
example : ¬ (∀ (D : Int) (balls : List Ball) (d : Dir) (q : E),
    ¬ FreeLine (Config D balls) q d.p.toE) := by
  intro h
  exact h 1 [] ⟨⟨0, 0, 1⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, .leaf 0 0 0⟩ 0
    (by rintro b ⟨bl, hbl, -⟩ t; simp at hbl)

-- (b) The conclusion is not vacuous for lack of a configuration: there really are balls, the
--     direction list really has 49 entries, and `Config` really is inhabited.
example : balls.length = 19 := by decide
example : dirs.length = 49 := by decide
example : ((D : ℝ)⁻¹ • (⟨0, 0, 0⟩ : V3).toE + (⟨0, 0, 0⟩ : V3).toE, (707 : ℝ) / 2000)
    ∈ Config D balls :=
  ⟨⟨⟨0, 0, 0⟩, 707, 2000⟩, by simp [balls], ⟨0, 0, 0⟩, by norm_num⟩

end

end Horizon
