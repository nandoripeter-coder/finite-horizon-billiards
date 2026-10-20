/-
  `shrink δn δd b`: the ball `b` with radius reduced by `δn / δd` (no Mathlib, for kernel-checked data).
-/
import Horizon.D4.Check

namespace Horizon.D4

def shrink (δn δd : Int) (b : Ball) : Ball := ⟨b.c, b.rn * δd - δn * b.rd, b.rd * δd⟩

end Horizon.D4
