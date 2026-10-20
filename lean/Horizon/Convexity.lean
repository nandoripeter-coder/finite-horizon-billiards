/-
  Layer 2, part 3: four corners give the whole box.

  The certificate checks only the four corners of each leaf box.  What licenses that is convexity
  of a ball, applied twice: a box is swept out by segments in the first coordinate, and those
  segments are swept out by a segment in the second.  No `convexHull` and no Carathéodory --
  `Convex.segment_subset` twice is the whole argument, which is why the four-corner design is
  cheap to formalise as well as cheap to check.

  Nothing here is specific to balls: it is proved for an arbitrary convex set and then specialised,
  so the same lemma would serve if the scatterers were replaced by any convex bodies (which is the
  generality of Nándori–Szász–Varjú).
-/

import Horizon.Gram
import Mathlib.Analysis.Normed.Module.Convex

namespace Horizon

noncomputable section

variable {S : Set E}

/-- A point of an affine segment `t ↦ t • U + c` lies in any convex set containing its endpoints. -/
lemma affine_mem (hS : Convex ℝ S) (U c : E) {t0 t1 t : ℝ}
    (h0 : t0 • U + c ∈ S) (h1 : t1 • U + c ∈ S) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    t • U + c ∈ S := by
  rcases eq_or_lt_of_le (ht0.trans ht1) with h | h
  · -- degenerate: the segment is a point
    have : t = t0 := le_antisymm (h ▸ ht1) ht0
    simpa [this] using h0
  · set l : ℝ := (t - t0) / (t1 - t0) with hl
    have hpos : 0 < t1 - t0 := sub_pos.2 h
    have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 ht0) hpos.le
    have hl1 : l ≤ 1 := (div_le_one hpos).2 (by linarith)
    have hcomb : (1 - l) * t0 + l * t1 = t := by
      rw [hl]; field_simp; ring
    have key : t • U + c = (1 - l) • (t0 • U + c) + l • (t1 • U + c) := by
      rw [← hcomb]; module
    rw [key]
    exact hS h0 h1 (by linarith) hl0 (by ring)

/-- **Four corners give the box.**  For the affine map `(x,y) ↦ x • U + y • V + c`, a point of
`[x0,x1] × [y0,y1]` lies in any convex set containing the four corner images. -/
lemma box_mem (hS : Convex ℝ S) (U V c : E) {x0 x1 y0 y1 x y : ℝ}
    (h00 : x0 • U + (y0 • V + c) ∈ S) (h10 : x1 • U + (y0 • V + c) ∈ S)
    (h01 : x0 • U + (y1 • V + c) ∈ S) (h11 : x1 • U + (y1 • V + c) ∈ S)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1) :
    x • U + (y • V + c) ∈ S := by
  -- sweep in x along the two horizontal edges
  have e0 : x • U + (y0 • V + c) ∈ S := affine_mem hS U _ h00 h10 hx0 hx1
  have e1 : x • U + (y1 • V + c) ∈ S := affine_mem hS U _ h01 h11 hx0 hx1
  -- then sweep in y between them
  have := affine_mem hS V (x • U + c)
    (by simpa [add_comm, add_left_comm, add_assoc] using e0)
    (by simpa [add_comm, add_left_comm, add_assoc] using e1) hy0 hy1
  simpa [add_comm, add_left_comm, add_assoc] using this

/-- The specialisation actually used: a ball is convex, so a box whose four corners are strictly
inside a ball lies strictly inside it. -/
lemma box_mem_ball (z : E) (r : ℝ) (U V c : E) {x0 x1 y0 y1 x y : ℝ}
    (h00 : dist (x0 • U + (y0 • V + c)) z < r) (h10 : dist (x1 • U + (y0 • V + c)) z < r)
    (h01 : dist (x0 • U + (y1 • V + c)) z < r) (h11 : dist (x1 • U + (y1 • V + c)) z < r)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1) :
    dist (x • U + (y • V + c)) z < r :=
  Metric.mem_ball.1 <|
    box_mem (convex_ball z r) U V c (Metric.mem_ball.2 h00) (Metric.mem_ball.2 h10)
      (Metric.mem_ball.2 h01) (Metric.mem_ball.2 h11) hx0 hx1 hy0 hy1

end

end Horizon
