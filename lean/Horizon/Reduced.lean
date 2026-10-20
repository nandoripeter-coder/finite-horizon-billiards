/-
  The reduced-basis coefficient bound: the analytic half of enumeration completeness.

  `Bases.lean` checks, for each of the 1813 normals, that the emitted `(u,v)` spans `ℤ³ ∩ n⊥` and
  is Gauss-reduced.  What turns that into COMPLETENESS is the following: a reduced basis cannot
  hide a short vector behind large coefficients.

  Everything here is integer arithmetic on the Gram entries, in the style of `Hermite.lean`:
  writing `A = ⟪u,u⟫`, `B = ⟪u,v⟫`, `C = ⟪v,v⟫`, reducedness is `|2B| ≤ A ≤ C` and the squared
  length of `a·u + b·v` is `A a² + 2B ab + C b²`.  No geometry, no lattices, no reals.
-/
import Horizon.Bases
import Mathlib.Tactic

namespace Horizon

/-- `|a·u + b·v|²` in terms of the Gram entries. -/
def qform2 (A B C a b : Int) : Int := A * a * a + 2 * B * a * b + C * b * b

/-- **A reduced basis bounds the first coefficient.**  If `|2B| ≤ A ≤ C` then
`3 A a² ≤ 4 · |a u + b v|²`.

The content is that `A a² + 8B ab + 4C b² ≥ 0`: bounding `2B` below by `-A` and `C` below by `A`
turns it into `A(a² - 4|ab| + 4b²) = A(|a| - 2|b|)² ≥ 0`.  The two squares handed to `nlinarith`
are the two sign cases of `|a| - 2|b|`. -/
theorem three_A_sq_le (A B C a b : Int) (hB : 2 * B ≤ A) (hB' : -A ≤ 2 * B)
    (hAC : A ≤ C) : 3 * (A * a * a) ≤ 4 * qform2 A B C a b := by
  unfold qform2
  nlinarith [sq_nonneg (a + 2 * b), sq_nonneg (a - 2 * b), sq_nonneg a, sq_nonneg b,
             sq_nonneg (a * b),
             mul_le_mul_of_nonneg_right hAC (sq_nonneg b)]

/-- **...and the second.**  `3 C b² ≤ 4 · |a u + b v|²`. -/
theorem three_C_sq_le (A B C a b : Int) (hB : 2 * B ≤ A) (hB' : -A ≤ 2 * B)
    (hAC : A ≤ C) : 3 * (C * b * b) ≤ 4 * qform2 A B C a b := by
  unfold qform2
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg (2 * a - b), sq_nonneg a, sq_nonneg b,
             sq_nonneg (a * b),
             mul_le_mul_of_nonneg_right hAC (sq_nonneg b)]

#print axioms three_A_sq_le
#print axioms three_C_sq_le

end Horizon
