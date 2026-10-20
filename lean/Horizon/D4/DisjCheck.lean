/-
  d = 4: the integer disjointness checker (Mathlib-free, so that the kernel-checked chunks stay small).
  Its meaning is proved in `Horizon/D4/Disjoint.lean`.
-/

import Horizon.D4.Check

namespace Horizon.D4

/-- `d mod D`, in `[0, D)`. -/
@[inline] def modD (a D : Int) : Int := ((a % D) + D) % D

/-- `min(d', D − d')` for one coordinate. -/
@[inline] def minImg (D a : Int) : Int := min (modD a D) (D - modD a D)

/-- The pair test. -/
def sepOk (D : Int) (b1 b2 : Ball) : Bool :=
  let m0 := minImg D (b1.c.a - b2.c.a)
  let m1 := minImg D (b1.c.b - b2.c.b)
  let m2 := minImg D (b1.c.c - b2.c.c)
  let m3 := minImg D (b1.c.d - b2.c.d)
  let s := b1.rn * b2.rd + b2.rn * b1.rd
  decide (s * s * (D * D) < (m0 * m0 + m1 * m1 + m2 * m2 + m3 * m3) * ((b1.rd * b2.rd) * (b1.rd * b2.rd)))

/-- One ball against every later one. -/
def rowOk (D : Int) (b : Ball) (rest : List Ball) : Bool := rest.all (sepOk D b)

/-- Rows `i, i+1, …, i+n−1`. -/
def rowsOk (D : Int) (balls : List Ball) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 =>
      (match balls[i]? with
       | some b => rowOk D b (balls.drop (i + 1))
       | none => true)
      && rowsOk D balls (i + 1) n

/-- Every ball has radius below `1/2`, with positive denominators. -/
def smallOk (balls : List Ball) : Bool :=
  balls.all (fun b => decide (0 < b.rd ∧ 0 ≤ b.rn ∧ 2 * b.rn < b.rd))

end Horizon.D4
