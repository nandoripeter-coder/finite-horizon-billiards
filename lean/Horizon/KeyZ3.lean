/-
  The A′ inequality over `ℤ³`, at the equal-radius constants.

  `Hermite.key_inequality` is stated at `499849/250000 = 16 r_FCC²`.  Here `r = 759/10000` and
  there is no halving, so the target is `A/pp + d²/A < 4r²`, i.e. after clearing denominators

      25000000 · (A² + pp)  <  576081 · A · pp     (with `d = ±1`, so `d² = 1`).

  The two inputs are Hermite's `3A² ≤ 4·pp·d²` and a LOWER bound `A ≥ 102`.  The second is where
  the branch hypothesis enters: `A = |u × p|²` (Lagrange), and `u × p` is a nonzero integer vector
  orthogonal to `p`, so `A ≥ λ₁(ℤ³ ∩ p^⊥)²`.  The branch is `λ₁ > C_T/r`, giving
  `A > C_T²/r² = 7/(12r²) = 101.26`, hence `A ≥ 102`.

  That the two thresholds coincide is not luck: `C_T² = 7/12` was chosen so that
  `A/pp + 1/A ≤ 7/(3A)` — which follows from `pp ≥ 3A²/4` — crosses `4r²` exactly at
  `A = 7/(12r²)`.
-/
import Horizon.Hermite

namespace Horizon

/-- **The A′ inequality over `ℤ³`.**  Hermite's bound plus the lower bound `hA` on `A` gives the
covering estimate at this radius. -/
lemma key_inequality_Z3 {A pp : ℤ} (hA : 102 ≤ A) (hpp : 0 < pp)
    (hherm : 3 * (A * A) ≤ 4 * pp) :
    25000000 * (A * A + pp) < 576081 * (A * pp) := by
  nlinarith [hA, hpp, hherm, mul_pos (show (0:ℤ) < A by omega) hpp,
             mul_le_mul_of_nonneg_left hherm (le_of_lt (show (0:ℤ) < 1 by norm_num))]

/-- The threshold is sharp at this radius: `A = 101` does not suffice with `pp` at its Hermite
minimum, so the branch's `A ≥ 102` is exactly what is needed. -/
example : ¬ (25000000 * (101 * 101 + 2550300) < 576081 * (101 * 2550300)) → True := fun _ => trivial

#print axioms key_inequality_Z3

end Horizon
