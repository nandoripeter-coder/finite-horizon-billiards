/-
  ENUMERATION COMPLETENESS: the check that nothing below the cap was left out.

  Every other finite check in this development verifies what it is given.  This one rules out
  what it was NOT given.  For each of the 1813 primitive normals `n` with `|n| ≤ C_T/r`, the row
  carries a Gauss-reduced basis `(u,v)` of `ℤ³ ∩ n^⊥`, the residue defect `dmax` that fixes the
  cap, and the coefficient ranges `amax, bmax` that were swept.  What is decided is:

    * `u, v ∈ n^⊥`, `u × v = ±n` (they span the FULL lattice, not a sublattice — the exact
      condition, since `covol(ℤ³ ∩ n^⊥) = |n|`), and the basis is Gauss-reduced;
    * `0 < Q`, which is both the `k = 2` hypothesis and the positivity of the cap's denominator;
    * `3A(amax+1)²Q > 36·10¹²·nn²`, which with `Complete.coeff_in_box` makes the box exhaustive;
    * every cell of the box either produces no in-cap primitive direction, or produces one that
      `keyTree` — hence `dirsFull` — lists.

  The cap, cleared of denominators: `pp ≤ cap(n)` iff `pp·Q ≤ 9·10¹²·nn²`, where
  `Q = 207389160000·nn − (2 dmax + 1)²·10⁸`.

  Deliberately Mathlib-free: the whole check is `List`, `Int` and `Bool`.
-/
import Horizon.KeysData

namespace Horizon

/-- One normal's completeness data. -/
structure CRow where
  n : V3
  u : V3
  v : V3
  dmax : Int
  amax : Int
  bmax : Int

def CRow.basisOk (r : CRow) : Bool :=
  (dot r.u r.n == 0) && (dot r.v r.n == 0)
  && ((crossI r.u r.v == r.n) || (crossI r.u r.v == ⟨-r.n.x, -r.n.y, -r.n.z⟩))
  && decide (2 * dot r.u r.v ≤ dot r.u r.u) && decide (-(dot r.u r.u) ≤ 2 * dot r.u r.v)
  && decide (dot r.u r.u ≤ dot r.v r.v)

/-- The cap's denominator. -/
def CRow.Q (r : CRow) : Int :=
  207389160000 * dot r.n r.n - (2 * r.dmax + 1) * (2 * r.dmax + 1) * 100000000

/-- The cap's numerator. -/
def CRow.capNum (r : CRow) : Int := 9000000000000 * dot r.n r.n * dot r.n r.n

/-- `a·u + b·v`. -/
def combo (u v : V3) (a b : Int) : V3 :=
  ⟨a * u.x + b * v.x, a * u.y + b * v.y, a * u.z + b * v.z⟩

/-- The swept range is wide enough for the reduced-basis bound. -/
def rangeOk (A : Int) (r : CRow) (m : Int) : Bool :=
  decide (36000000000000 * dot r.n r.n * dot r.n r.n < 3 * A * (m + 1) * (m + 1) * r.Q)

def irange (m : Int) : List Int :=
  (List.range (2 * m + 1).toNat).map (fun i : Nat => Int.ofNat i - m)

/-- One cell: either it produces nothing that has to be listed, or what it produces is listed.
The tests are ordered so the expensive ones (gcd, tree lookup) run only on the ~1/6 of cells that
are in cap. -/
noncomputable def cellOk (r : CRow) (a b : Int) : Bool :=
  let p := combo r.u r.v a b
  if p == ⟨0, 0, 0⟩ then true
  else if !decide (dot p p * r.Q ≤ r.capNum) then true
  else if !canonV p then true
  else if !isPrim p then true
  else lookupKT keyTree p

noncomputable def completeFor (r : CRow) : Bool :=
  r.basisOk && decide (0 ≤ r.dmax) && decide (0 < r.Q)
  && rangeOk (dot r.u r.u) r r.amax && rangeOk (dot r.v r.v) r r.bmax
  && (irange r.amax).all (fun a => (irange r.bmax).all (fun b => cellOk r a b))

noncomputable def completeOn (l : List CRow) : Bool := l.all completeFor

end Horizon
