/-
  Layer 2, part 1: the quadtree tiles the unit cell.

  This file is geometry-free.  It says nothing about balls, planes or lattices: only that the
  boxes named by the leaves of a `Cert` exhaust the cell, in the same integer coordinates the
  checker uses.  Everything here is exact integer arithmetic.

  This is the payoff of the quadtree decision in `Check.lean`.  Had the certificate been a flat
  list of boxes, the tiling would be an obligation quadratic in their number -- ~3000 boxes shown
  pairwise disjoint, plus a total-area computation.  As a tree it is one induction whose node case
  is a trichotomy on two midpoints.

  The two results are exactly what the geometry in part 2 consumes:
    `locate_mem`     -- the leaf `locate` returns has a box containing the point;
    `locate_checked` -- if `walk` accepted the tree, that leaf's own check passed.
-/

import Horizon.Check
import Mathlib.Tactic.Linarith

namespace Horizon

/-- A box `[x0,x1] × [y0,y1]`, coordinates in units of `1/twoE`. -/
structure Box where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  twoE : Int
deriving Repr

/-- A point `(x/twoE, y/twoE)`.  Its scale is independent of any box's. -/
structure Pt where
  x : Int
  y : Int
  twoE : Int
deriving Repr

/-- `p` lies in `b`.  Cross-multiplied, so it is an integer statement: `x0/b.twoE ≤ p.x/p.twoE`
becomes `x0 * p.twoE ≤ p.x * b.twoE`. -/
def Pt.inBox (p : Pt) (b : Box) : Prop :=
  b.x0 * p.twoE ≤ p.x * b.twoE ∧ p.x * b.twoE ≤ b.x1 * p.twoE ∧
  b.y0 * p.twoE ≤ p.y * b.twoE ∧ p.y * b.twoE ≤ b.y1 * p.twoE

/-- The four children, at doubled resolution.  Midpoints are exact after doubling, which is why
the certificate never needs a rational coordinate.  These mirror the four recursive calls in
`Check.walk` and must stay in step with them. -/
def Box.sw (b : Box) : Box := ⟨2*b.x0, b.x0+b.x1, 2*b.y0, b.y0+b.y1, 2*b.twoE⟩
def Box.se (b : Box) : Box := ⟨b.x0+b.x1, 2*b.x1, 2*b.y0, b.y0+b.y1, 2*b.twoE⟩
def Box.nw (b : Box) : Box := ⟨2*b.x0, b.x0+b.x1, b.y0+b.y1, 2*b.y1, 2*b.twoE⟩
def Box.ne (b : Box) : Box := ⟨b.x0+b.x1, 2*b.x1, b.y0+b.y1, 2*b.y1, 2*b.twoE⟩

/-- Walk down to the leaf whose box contains `p`, returning the leaf's data and its box.

Total: a leaf returns itself, so there is no `Option` and no fuel.  The branch conditions are the
same comparisons `Check.walk` makes when it subdivides. -/
def locate : Cert → Box → Pt → (Nat × Int × Int) × Box
  | .leaf i j k, b, _ => ((i, j, k), b)
  | .node sw se nw ne, b, p =>
      if 2 * p.x * b.twoE ≤ (b.x0 + b.x1) * p.twoE then
        if 2 * p.y * b.twoE ≤ (b.y0 + b.y1) * p.twoE then locate sw b.sw p
        else locate nw b.nw p
      else
        if 2 * p.y * b.twoE ≤ (b.y0 + b.y1) * p.twoE then locate se b.se p
        else locate ne b.ne p

/-- **The tiling statement.**  If `p` is in the box, it is in the box of the leaf `locate` finds.

The node case is where the quadtree earns its place: each child bound is either one of the
parent's bounds doubled, or exactly the branch condition just decided.  No disjointness, no areas.
-/
theorem locate_mem : ∀ (c : Cert) (b : Box) (p : Pt), p.inBox b → p.inBox (locate c b p).2 := by
  intro c
  induction c with
  | leaf i j k => intro b p h; exact h
  | node sw se nw ne ihsw ihse ihnw ihne =>
      intro b p h
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [locate]
      by_cases hx : 2 * p.x * b.twoE ≤ (b.x0 + b.x1) * p.twoE <;>
        by_cases hy : 2 * p.y * b.twoE ≤ (b.y0 + b.y1) * p.twoE
      · rw [if_pos hx, if_pos hy]
        refine ihsw _ _ ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Box.sw] <;> linarith
      · rw [if_pos hx, if_neg hy]
        simp only [not_le] at hy
        refine ihnw _ _ ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Box.nw] <;> linarith
      · rw [if_neg hx, if_pos hy]
        simp only [not_le] at hx
        refine ihse _ _ ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Box.se] <;> linarith
      · rw [if_neg hx, if_neg hy]
        simp only [not_le] at hx hy
        refine ihne _ _ ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Box.ne] <;> linarith

/-- **The soundness statement.**  If `walk` accepted the tree over `b`, then the leaf `locate`
returns had its own four-corner check pass, on its own box.

This is what carries layer 1's arithmetic down to the leaf the geometry will use.  The fuel is not
a side condition: `walk` returns `false` at a node when it runs out, so `hw` supplies it. -/
theorem locate_checked (g : Int × Int × Int) (pp D : Int) (balls : List Ball)
    (coords : List (Int × Int)) :
    ∀ (c : Cert) (b : Box) (p : Pt) (fuel : Nat),
      walk g pp D balls coords c b.x0 b.x1 b.y0 b.y1 b.twoE fuel = true →
      walk g pp D balls coords
        (.leaf (locate c b p).1.1 (locate c b p).1.2.1 (locate c b p).1.2.2)
        (locate c b p).2.x0 (locate c b p).2.x1 (locate c b p).2.y0 (locate c b p).2.y1
        (locate c b p).2.twoE fuel = true := by
  intro c
  induction c with
  | leaf i j k => intro b p fuel hw; exact hw
  | node sw se nw ne ihsw ihse ihnw ihne =>
      intro b p fuel hw
      cases fuel with
      | zero => simp [walk] at hw
      | succ n =>
          rw [walk] at hw
          simp only [Bool.and_eq_true] at hw
          obtain ⟨⟨⟨hsw, hse⟩, hnw⟩, hne⟩ := hw
          rw [locate]
          by_cases hx : 2 * p.x * b.twoE ≤ (b.x0 + b.x1) * p.twoE <;>
            by_cases hy : 2 * p.y * b.twoE ≤ (b.y0 + b.y1) * p.twoE
          · rw [if_pos hx, if_pos hy]; exact ihsw b.sw p n hsw
          · rw [if_pos hx, if_neg hy]; exact ihnw b.nw p n hnw
          · rw [if_neg hx, if_pos hy]; exact ihse b.se p n hse
          · rw [if_neg hx, if_neg hy]; exact ihne b.ne p n hne

end Horizon
