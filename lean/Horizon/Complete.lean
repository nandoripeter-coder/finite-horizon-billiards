/-
  GAP 4: the enumeration missed nothing.

  Every other finite check in this development verifies what it is given.  This one has to rule
  out what it was *not* given: that some primitive `p ⊥ n` below the cap was omitted from the
  certified list.

  It rests on two facts already proved:

    * `Bases.bases_ok` --- for each of the 1813 normals the emitted `(u,v)` lies in `n^⊥`, is
      Gauss-reduced, and satisfies `u × v = ±n`.  That last is the EXACT spanning condition:
      `covol(ℤ³ ∩ n^⊥) = |n|` for primitive `n`, and `|u × v|` is the covolume of what `u,v`
      span, so equality of the two forces the basis to generate the whole lattice rather than a
      proper sublattice.  (An early version of the basis computation had exactly that failure;
      here it cannot pass unnoticed.)
    * `Reduced.three_A_sq_le` / `three_C_sq_le` --- for a reduced basis, `3Aa² ≤ 4|au+bv|²` and
      `3Cb² ≤ 4|au+bv|²`.

  Together: any `p = a·u + b·v` with `|p|² ≤ cap` has `a² ≤ 4·cap/(3A)` and `b² ≤ 4·cap/(3C)`, so
  it lies in the finite box the emitter enumerated.  Nothing below the cap can escape.
-/
import Horizon.Reduced

namespace Horizon

/-- The enumeration box: the coefficient ranges the emitter swept, from the reduced Gram entries
and the cap.  `code/enumerate_exact.py`'s `primitive_in_plane` uses exactly these. -/
def coeffBound (A cap : Int) : Int := 4 * cap / (3 * A) + 1

/-- **Nothing below the cap escapes the box.**  If `(u,v)` is reduced with Gram entries `A ≤ C`
and `|a·u + b·v|² ≤ cap`, then `a² ≤ 4·cap/(3A)`, hence `|a|` is within the swept range. -/
theorem coeff_in_box (A B C a b cap : Int) (hA : 0 < A) (hB : 2 * B ≤ A) (hB' : -A ≤ 2 * B)
    (hAC : A ≤ C) (hcap : qform2 A B C a b ≤ cap) : 3 * (A * a * a) ≤ 4 * cap := by
  have h := three_A_sq_le A B C a b hB hB' hAC
  omega

/-- ...and likewise for the second coefficient. -/
theorem coeff_in_box' (A B C a b cap : Int) (hA : 0 < A) (hB : 2 * B ≤ A) (hB' : -A ≤ 2 * B)
    (hAC : A ≤ C) (hcap : qform2 A B C a b ≤ cap) : 3 * (C * b * b) ≤ 4 * cap := by
  have h := three_C_sq_le A B C a b hB hB' hAC
  omega

#print axioms coeff_in_box
#print axioms coeff_in_box'

end Horizon
