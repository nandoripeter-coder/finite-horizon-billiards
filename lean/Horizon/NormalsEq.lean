/-
  Which normals the density table has to contain, and the proof that it contains them.

  `CoverEq.coverLine_of_large` handles every primitive `n` with `|n|² ≥ 44`, since then
  `1/2 < r|n|` and one ball plus the integer translates already suffice.  Below that the density
  table of `DenseData.lean` is needed, and the table is a *generated list*: nothing so far rules
  out that a normal was left out of it.

  This file closes that.  `normGen` re-runs the emitter's enumeration inside Lean --- the same
  box, the same order, the same predicate --- and `normGen_eq` checks by `decide` that its output
  is exactly the list of normals the table carries.  Membership of an arbitrary short primitive
  `n` in `normGen` is then a box-membership argument, not a search.

  Deliberately Mathlib-free: the `decide` runs on `List`, `Int` and `Bool` only.
-/
import Horizon.Dense
import Horizon.Keys

namespace Horizon

set_option maxHeartbeats 1000000
set_option maxRecDepth 400000

/-- The rows of the table, flattened out of the emitter's chunking. -/
def denseRows : List (V3 × Int × List (Nat × Int)) := denseChunks.flatten

/-- The normals the table covers. -/
def denseNormals : List V3 := denseRows.map Prod.fst

/-- `|n|² ≤ 101` forces every coordinate into `[-10,10]`. -/
def rng6 : List Int := (List.range 21).map (fun i : Nat => Int.ofNat i - 10)

def boxV : List V3 :=
  rng6.flatMap (fun a => rng6.flatMap (fun b => rng6.map (fun c => (⟨a, b, c⟩ : V3))))

/-- The emitter's predicate: primitive, canonical sign, and `|n|² ≤ 44 = ⌊1/(2r)²⌋ + 1`. -/
def normPred (n : V3) : Bool := isPrim n && decide (dot n n ≤ 101) && canonV n

/-- The enumeration, re-run in Lean. -/
def normGen : List V3 := boxV.filter normPred

/-- **The table contains exactly the normals the enumeration produces.**  Same box, same order,
same predicate — so this is a list equality, not a membership search. -/
theorem normGen_eq : normGen = denseNormals := by decide

example : denseNormals.length = 1813 := by decide

/-! ### box membership -/

theorem mem_rng6 {a : Int} (h1 : -10 ≤ a) (h2 : a ≤ 10) : a ∈ rng6 := by
  have hlt : (a + 10).toNat < 21 := by omega
  have heq : ((a + 10).toNat : Int) - 10 = a := by omega
  exact List.mem_map.2 ⟨(a + 10).toNat, List.mem_range.2 hlt, heq⟩

theorem mem_boxV {n : V3} (hx : -10 ≤ n.x ∧ n.x ≤ 10) (hy : -10 ≤ n.y ∧ n.y ≤ 10)
    (hz : -10 ≤ n.z ∧ n.z ≤ 10) : n ∈ boxV := by
  obtain ⟨x, y, z⟩ := n
  refine List.mem_flatMap.2 ⟨x, mem_rng6 hx.1 hx.2, ?_⟩
  refine List.mem_flatMap.2 ⟨y, mem_rng6 hy.1 hy.2, ?_⟩
  exact List.mem_map.2 ⟨z, mem_rng6 hz.1 hz.2, rfl⟩

end Horizon
