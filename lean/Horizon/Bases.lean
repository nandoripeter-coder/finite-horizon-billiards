/-
  The kernel bases behind ENUMERATION COMPLETENESS.

  Every finite check in this development so far verifies what it is given.  Completeness is the
  first that must rule out what it was NOT given: that the certified list contains every primitive
  `p ⊥ n` below the cap of an earlier equal-radius configuration, for each of its 1813 normals.

  It reduces to three decidable facts about an emitted basis `(u,v)` of `ℤ³ ∩ n⊥`:

    * `u, v ∈ n⊥`;
    * `u × v = ±n` -- they span the FULL lattice.  This is exact, not an estimate:
      `covol(ℤ³ ∩ n⊥) = |n|` for primitive `n`, and `|u × v|` is the covolume of what `u,v` span,
      with `u × v` parallel to `n`.  It is also precisely a defect an early version of the
      basis computation had -- returning a sublattice for 19.6% of normals --
      turned into a check that cannot be skipped;
    * the basis is Gauss-reduced, `|2⟪u,v⟫| ≤ ⟪u,u⟫ ≤ ⟪v,v⟫`.

  Given these, for `x = a·u + b·v`,
      `|x|² ≥ |u|²(a² − |ab| + b²) ≥ (3/4)a²|u|²`  and  `≥ (3/4)b²|v|²`,
  from `(|b| − |a|/2)² ≥ 0` and `(|a| − |b|/2)² ≥ 0`.  That bounds the coefficients, so a finite
  enumeration range is provably exhaustive.  THAT inequality is not proved here; this file
  establishes only the decidable side.
-/
import Horizon.BasesData

namespace Horizon

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000000

/-- `u × v`, as an integer vector. -/
def crossV (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- The three conditions on one `(n, u, v)`. -/
def basisOk (t : V3 × V3 × V3) : Bool :=
  let n := t.1; let u := t.2.1; let v := t.2.2
  (dot u n == 0) && (dot v n == 0)
  && ((crossV u v == n) || (crossV u v == ⟨-n.x, -n.y, -n.z⟩))
  && (2 * dot u v ≤ dot u u) && (-(dot u u) ≤ 2 * dot u v) && (dot u u ≤ dot v v)

/-- Every one of the 1813 emitted bases lies in its plane, spans the full lattice, and is
Gauss-reduced. -/
theorem bases_ok : kerBases.all basisOk = true := by decide

#print axioms bases_ok

example : kerBases.length = 1813 := by decide

end Horizon
