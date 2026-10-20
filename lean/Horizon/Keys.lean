/-
  A lookup tree over the directions of the index set.

  Enumeration completeness asks, for 573816 (normal, coefficient) cells, whether the direction
  the cell produces is one the certificate lists.  Against a 225709-element list that is 6.5e10
  kernel steps; against a balanced tree over buckets of 32 it is about 20 comparisons each.

  The tree carries no invariant.  `lookupKT_sound` says only that a hit is a member of the
  flattening, and is proved by induction — so a mis-ordered tree cannot make anything true, it
  can only make the completeness `decide` fail.
-/
import Horizon.Check

namespace Horizon

/-- `n` is primitive. -/
def isPrim (n : V3) : Bool := Int.gcd ((Int.gcd n.x n.y : Nat) : Int) n.z == 1

/-- One of each `±` pair: the first nonzero coordinate is positive. -/
def canonV (n : V3) : Bool :=
  decide (0 < n.x) || (n.x == 0 && (decide (0 < n.y) || (n.y == 0 && decide (0 < n.z))))

/-- The integer cross product.  Same body as `LemmaG.crossP`, which lives downstream of Mathlib;
`crossI_eq` records that they agree. -/
def crossI (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- A lexicographic search tree over `V3`, with the leaves scanned linearly. -/
inductive KT where
  | leaf (ks : List V3) : KT
  | node (piv : V3) (l r : KT) : KT

/-- Lexicographic order on `V3`. -/
def ltV (a b : V3) : Bool :=
  decide (a.x < b.x) ||
    (a.x == b.x && (decide (a.y < b.y) || (a.y == b.y && decide (a.z < b.z))))

/-- Lookup, written with `KT.rec` rather than by pattern matching.

The equation compiler turns structural recursion into `brecOn`, whose unfolding materialises the
course-of-values structure for the WHOLE tree -- so every lookup would walk all 225709 keys, at
about 0.8 GB per normal.  `KT.rec` reduces by iota and the unused branch is never forced. -/
noncomputable def lookupKT (t : KT) (p : V3) : Bool :=
  KT.rec (motive := fun _ => Bool)
    (fun ks => ks.contains p)
    (fun piv _ _ bl br => if ltV p piv then bl else br) t

@[simp] theorem lookupKT_leaf (ks : List V3) (p : V3) :
    lookupKT (.leaf ks) p = ks.contains p := rfl

@[simp] theorem lookupKT_node (piv : V3) (l r : KT) (p : V3) :
    lookupKT (.node piv l r) p = if ltV p piv then lookupKT l p else lookupKT r p := rfl

def toListKT : KT → List V3
  | .leaf ks => ks
  | .node _ l r => toListKT l ++ toListKT r

/-- **A hit is a member.**  By induction: nothing about the ordering is used. -/
theorem lookupKT_sound : ∀ (t : KT) (p : V3), lookupKT t p = true → p ∈ toListKT t := by
  intro t
  induction t with
  | leaf ks =>
      intro p h
      simpa [toListKT] using List.mem_of_elem_eq_true h
  | node piv l r ihl ihr =>
      intro p h
      rw [lookupKT_node] at h
      by_cases hc : ltV p piv
      · rw [if_pos hc] at h
        exact List.mem_append_left _ (ihl p h)
      · rw [if_neg hc] at h
        exact List.mem_append_right _ (ihr p h)

end Horizon
