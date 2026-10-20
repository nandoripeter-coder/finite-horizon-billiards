/-
  Layer 2, part 4: from the checker's integer inequality to a real distance, and from one cell to
  the whole plane.

  `cornerOk` compares two integers.  `norm_lt_of_cornerOk` turns that comparison into the geometric
  statement it was designed to encode -- a point of the projected plane is strictly nearer than
  `rn/rd` to a site -- using the Gram bridge and nothing else.  This is the last place where the
  integer world and the real world touch; everything after it is geometry.

  Periodicity is then immediate in these coordinates, which is the point of stating the covering
  in the basis `π_p u, π_p v`: sites are indexed by `(i, j, k)` with `(j,k)` ranging over all of
  `ℤ²`, so translating a point by an integer vector just shifts `(j,k)`.  No quotient and no
  fundamental-domain bookkeeping.
-/

import Horizon.Convexity
import Horizon.Cell

namespace Horizon

noncomputable section

/-- The plane vector with coordinates `(a, b)` in the basis `π_p u, π_p v`. -/
def pt (p u v : V3) (a b : ℝ) : E := a • projP p.toE u.toE + b • projP p.toE v.toE

lemma pt_qform (p u v : V3) (hp : dot p p ≠ 0) (a b : ℝ) :
    ((dot p p : Int) : ℝ) * ‖pt p u v a b‖ ^ 2
      = ((gram p u v).1 : ℝ) * a ^ 2 + 2 * ((gram p u v).2.1 : ℝ) * a * b
        + ((gram p u v).2.2 : ℝ) * b ^ 2 :=
  gram_bridge p u v hp a b

/-- **The checker's inequality is a distance bound.**  If `cornerOk` holds for the integer offset
`(dx, dy)` at denominator `den`, the corresponding plane vector is shorter than `rn/rd`. -/
lemma norm_lt_of_cornerOk (p u v : V3) (hp : 0 < dot p p) {den rn rd dx dy : Int}
    (hden : 0 < den) (hrn : 0 < rn) (hrd : 0 < rd)
    (h : cornerOk (gram p u v) (dot p p) den rn rd dx dy = true) :
    ‖pt p u v ((dx : ℝ) / den) ((dy : ℝ) / den)‖ < (rn : ℝ) / rd := by
  -- the integer inequality, as a statement about reals
  have hInt : qform (gram p u v) dx dy * (rd * rd) < rn * rn * (den * den) * dot p p := by
    simpa [cornerOk] using h
  have hR : ((qform (gram p u v) dx dy : Int) : ℝ) * ((rd : ℝ) * rd)
      < (rn : ℝ) * rn * ((den : ℝ) * den) * ((dot p p : Int) : ℝ) := by exact_mod_cast hInt
  have hp0 : (0:ℝ) < ((dot p p : Int) : ℝ) := by exact_mod_cast hp
  have hden0 : (0:ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hrd0 : (0:ℝ) < (rd : ℝ) := by exact_mod_cast hrd
  have hrn0 : (0:ℝ) < (rn : ℝ) := by exact_mod_cast hrn
  -- the Gram bridge, at the rational point (dx/den, dy/den)
  have hbridge := pt_qform p u v (ne_of_gt hp) ((dx : ℝ) / den) ((dy : ℝ) / den)
  set N := ‖pt p u v ((dx : ℝ) / den) ((dy : ℝ) / den)‖ with hN
  have hnn : 0 ≤ N := norm_nonneg _
  -- clear the denominators of the bridge rather than dividing
  have hclear : ((dot p p : Int) : ℝ) * N ^ 2 * ((den : ℝ) * den)
      = ((qform (gram p u v) dx dy : Int) : ℝ) := by
    rw [hbridge]; simp only [qform]; push_cast; field_simp; try ring
  -- so N² rd² < rn², since pp and den² are positive
  have hsq : N ^ 2 * (rd : ℝ) ^ 2 < (rn : ℝ) ^ 2 := by
    have hpos : (0:ℝ) < ((dot p p : Int) : ℝ) * ((den : ℝ) * den) := by positivity
    rw [← hclear] at hR
    have step : (((dot p p : Int) : ℝ) * ((den : ℝ) * den)) * (N ^ 2 * (rd : ℝ) ^ 2)
        < (((dot p p : Int) : ℝ) * ((den : ℝ) * den)) * ((rn : ℝ) ^ 2) := by
      linear_combination hR
    exact lt_of_mul_lt_mul_left step hpos.le
  rw [lt_div_iff₀ hrd0]
  nlinarith [hsq, mul_nonneg hnn hrd0.le, hrn0, hrd0]

/-- `pt` is linear in its coordinate pair. -/
lemma pt_sub (p u v : V3) (a b a' b' : ℝ) :
    pt p u v (a - a') (b - b') = pt p u v a b - pt p u v a' b' := by
  simp only [pt, sub_smul]; abel

/-- A point lies in the box `b`, in real coordinates.  Cross-multiplied by `twoE`, so this is the
real-coordinate analogue of `Pt.inBox`. -/
def inBoxR (b : Box) (x y : ℝ) : Prop :=
  (b.x0 : ℝ) ≤ x * b.twoE ∧ x * b.twoE ≤ (b.x1 : ℝ) ∧
  (b.y0 : ℝ) ≤ y * b.twoE ∧ y * b.twoE ≤ (b.y1 : ℝ)

/-- The site of ball `i` translated by `(j,k)`, in real coordinates. -/
def site (p u v : V3) (D : Int) (sc : Int × Int) (j k : Int) : E :=
  pt p u v ((modD sc.1 D + j * D : Int) / (D : ℝ)) ((modD sc.2 D + k * D : Int) / (D : ℝ))

/-- **The leaf case.**  If `leafOk` accepted the leaf, every point of its box is strictly inside
the named ball.  This is where the checker's coordinates -- corners at `x0 * D` over the common
denominator `den = D * twoE` -- are matched with the real ones. -/
lemma leaf_sound (p u v : V3) (hp : 0 < dot p p) {D twoE : Int} (hD : 0 < D) (hE : 0 < twoE)
    (bl : Ball) (hrn : 0 < bl.rn) (hrd : 0 < bl.rd) (sx sy x0 x1 y0 y1 j k : Int) (x y : ℝ)
    (hb : inBoxR ⟨x0, x1, y0, y1, twoE⟩ x y)
    (h : leafOk (gram p u v) (dot p p) D bl sx sy x0 x1 y0 y1 twoE j k = true) :
    ‖pt p u v x y - site p u v D (sx, sy) j k‖ < (bl.rn : ℝ) / bl.rd := by
  have hden : (0:Int) < D * twoE := mul_pos hD hE
  have hE0 : (0:ℝ) < (twoE : ℝ) := by exact_mod_cast hE
  have hD0 : (0:ℝ) < (D : ℝ) := by exact_mod_cast hD
  -- each corner, from the integer check to a distance
  have corner : ∀ a c : Int,
      cornerOk (gram p u v) (dot p p) (D * twoE) bl.rn bl.rd
        (a * D - (modD sx D + j * D) * twoE) (c * D - (modD sy D + k * D) * twoE) = true →
      ‖pt p u v ((a : ℝ) / twoE) ((c : ℝ) / twoE) - site p u v D (sx, sy) j k‖
        < (bl.rn : ℝ) / bl.rd := by
    intro a c hc
    have := norm_lt_of_cornerOk p u v hp hden hrn hrd hc
    rw [show ((a * D - (modD sx D + j * D) * twoE : Int) : ℝ) / ((D * twoE : Int) : ℝ)
          = (a : ℝ) / twoE - ((modD sx D + j * D : Int) : ℝ) / D by push_cast; field_simp; try ring,
        show ((c * D - (modD sy D + k * D) * twoE : Int) : ℝ) / ((D * twoE : Int) : ℝ)
          = (c : ℝ) / twoE - ((modD sy D + k * D : Int) : ℝ) / D by push_cast; field_simp; try ring,
        pt_sub] at this
    exact this
  simp only [leafOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h00, h10⟩, h01⟩, h11⟩ := h
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hb
  -- convexity: the four corners give the box
  have key := box_mem_ball (site p u v D (sx, sy) j k) ((bl.rn : ℝ) / bl.rd)
    (projP p.toE u.toE) (projP p.toE v.toE) 0
    (x0 := (x0 : ℝ) / twoE) (x1 := (x1 : ℝ) / twoE)
    (y0 := (y0 : ℝ) / twoE) (y1 := (y1 : ℝ) / twoE) (x := x) (y := y)
    (by simpa [dist_eq_norm, pt, add_zero] using corner x0 y0 h00)
    (by simpa [dist_eq_norm, pt, add_zero] using corner x1 y0 h10)
    (by simpa [dist_eq_norm, pt, add_zero] using corner x0 y1 h01)
    (by simpa [dist_eq_norm, pt, add_zero] using corner x1 y1 h11)
    (by rw [div_le_iff₀ hE0]; linarith) (by rw [le_div_iff₀ hE0]; linarith)
    (by rw [div_le_iff₀ hE0]; linarith) (by rw [le_div_iff₀ hE0]; linarith)
  simpa [dist_eq_norm, pt, add_zero] using key

/-- **The tree case.**  If `walk` accepted the certificate over a box, every point of that box is
strictly inside some named ball.  Induction on the tree: the leaf case is `leaf_sound`, and at a
node the point lies in one of the four children, whose check is one of the four conjuncts. -/
theorem walk_sound (p u v : V3) (hp : 0 < dot p p) {D : Int} (hD : 0 < D)
    (balls : List Ball) (coords : List (Int × Int))
    (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) :
    ∀ (c : Cert) (b : Box) (fuel : Nat) (x y : ℝ), 0 < b.twoE →
      walk (gram p u v) (dot p p) D balls coords c b.x0 b.x1 b.y0 b.y1 b.twoE fuel = true →
      inBoxR b x y →
      ∃ (i : Nat) (bl : Ball) (sc : Int × Int) (j k : Int),
        balls[i]? = some bl ∧ coords[i]? = some sc ∧
        ‖pt p u v x y - site p u v D sc j k‖ < (bl.rn : ℝ) / bl.rd := by
  intro c
  induction c with
  | leaf i j k =>
      rintro ⟨x0, x1, y0, y1, twoE⟩ fuel x y hE hw hb
      rw [walk] at hw
      rcases hbi : balls[i]? with _ | bl
      · rw [hbi] at hw; simp at hw
      · rcases hci : coords[i]? with _ | sc
        · rw [hbi, hci] at hw; simp at hw
        · rw [hbi, hci] at hw
          obtain ⟨hrn, hrd⟩ := hpos bl (List.mem_of_getElem? hbi)
          exact ⟨i, bl, sc, j, k, hbi, hci,
            leaf_sound p u v hp hD hE bl hrn hrd sc.1 sc.2 x0 x1 y0 y1 j k x y hb hw⟩
  | node sw se nw ne ihsw ihse ihnw ihne =>
      rintro ⟨x0, x1, y0, y1, twoE⟩ fuel x y hE hw hb
      cases fuel with
      | zero => rw [walk] at hw; simp at hw
      | succ n =>
        rw [walk] at hw
        simp only [Bool.and_eq_true] at hw
        obtain ⟨⟨⟨hsw, hse⟩, hnw⟩, hne⟩ := hw
        obtain ⟨hx0, hx1, hy0, hy1⟩ := hb
        have hE' : (0:Int) < twoE := hE
        have hE2 : (0:Int) < 2 * twoE := by omega
        by_cases hx : x * (2 * (twoE:ℝ)) ≤ ((x0:ℝ) + x1) <;>
          by_cases hy : y * (2 * (twoE:ℝ)) ≤ ((y0:ℝ) + y1)
        · exact ihsw ⟨2*x0, x0+x1, 2*y0, y0+y1, 2*twoE⟩ n x y hE2 hsw
            ⟨by push_cast; linarith, by push_cast; linarith,
             by push_cast; linarith, by push_cast; linarith⟩
        · exact ihnw ⟨2*x0, x0+x1, y0+y1, 2*y1, 2*twoE⟩ n x y hE2 hnw
            ⟨by push_cast; linarith, by push_cast; linarith,
             by push_cast; linarith, by push_cast; linarith⟩
        · exact ihse ⟨x0+x1, 2*x1, 2*y0, y0+y1, 2*twoE⟩ n x y hE2 hse
            ⟨by push_cast; linarith, by push_cast; linarith,
             by push_cast; linarith, by push_cast; linarith⟩
        · exact ihne ⟨x0+x1, 2*x1, y0+y1, 2*y1, 2*twoE⟩ n x y hE2 hne
            ⟨by push_cast; linarith, by push_cast; linarith,
             by push_cast; linarith, by push_cast; linarith⟩

/-- **Periodicity.**  A statement about sites indexed by `(j,k) ∈ ℤ²` that holds on the unit cell
holds everywhere: shifting the point by an integer vector shifts the index. -/
lemma cover_of_cover_cell {P : ℝ → ℝ → Int → Int → Prop}
    (hshift : ∀ (a b : ℝ) (j k m n : Int), P a b j k → P (a + m) (b + n) (j + m) (k + n))
    (hcell : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ∃ j k, P a b j k)
    (x y : ℝ) : ∃ j k, P x y j k := by
  obtain ⟨j, k, hjk⟩ := hcell (x - ⌊x⌋) (y - ⌊y⌋)
    (by simpa using Int.fract_nonneg x) (by simpa using (Int.fract_lt_one x).le)
    (by simpa using Int.fract_nonneg y) (by simpa using (Int.fract_lt_one y).le)
  refine ⟨j + ⌊x⌋, k + ⌊y⌋, ?_⟩
  have := hshift _ _ _ _ ⌊x⌋ ⌊y⌋ hjk
  simpa using this

/-- **LAYER 2.**  If the kernel-checked certificate for a direction passes, then the projected
balls cover the whole plane: for every coordinate pair `(x,y)` there is a ball of the
configuration and an integer translate of it that strictly contains the point.

This is the statement layer 3 consumes.  Its content is entirely geometric -- layer 1 supplies
`checkDir ... = true` for the 49 directions, and this turns each into a covering fact. -/
theorem checkDir_sound {D : Int} (hD : 0 < D) (balls : List Ball)
    (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) (d : Dir) (hp : 0 < dot d.p d.p)
    (h : checkDir D balls d = true) (x y : ℝ) :
    ∃ (i : Nat) (bl : Ball) (sc : Int × Int) (j k : Int),
      balls[i]? = some bl ∧
      (balls.map (fun b => siteCoords (det3 d.p d.u d.v) d.p d.u d.v b.c))[i]? = some sc ∧
      ‖pt d.p d.u d.v x y - site d.p d.u d.v D sc j k‖ < (bl.rn : ℝ) / bl.rd := by
  rw [checkDir] at h
  split at h
  · simp at h
  · -- the unit cell, from the tree induction
    have cell : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        ∃ (i : Nat) (bl : Ball) (sc : Int × Int) (j k : Int),
          balls[i]? = some bl ∧
          (balls.map (fun b => siteCoords (det3 d.p d.u d.v) d.p d.u d.v b.c))[i]? = some sc ∧
          ‖pt d.p d.u d.v a b - site d.p d.u d.v D sc j k‖ < (bl.rn : ℝ) / bl.rd := by
      intro a b ha ha' hb hb'
      exact walk_sound d.p d.u d.v hp hD balls _ hpos d.cert ⟨0, 1, 0, 1, 1⟩ 64 a b
        (by norm_num) h ⟨by simpa using ha, by simpa using ha', by simpa using hb, by simpa using hb'⟩
    -- periodicity: reduce into the cell, then shift the translate index back
    obtain ⟨i, bl, sc, j, k, h1, h2, h3⟩ := cell (x - ⌊x⌋) (y - ⌊y⌋)
      (by simpa using Int.fract_nonneg x) (by simpa using (Int.fract_lt_one x).le)
      (by simpa using Int.fract_nonneg y) (by simpa using (Int.fract_lt_one y).le)
    refine ⟨i, bl, sc, j + ⌊x⌋, k + ⌊y⌋, h1, h2, ?_⟩
    have hD0 : ((D : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hD)
    have key : pt d.p d.u d.v x y - site d.p d.u d.v D sc (j + ⌊x⌋) (k + ⌊y⌋)
        = pt d.p d.u d.v (x - ⌊x⌋) (y - ⌊y⌋) - site d.p d.u d.v D sc j k := by
      rw [site, site, ← pt_sub, ← pt_sub]
      congr 1 <;> push_cast <;> field_simp <;> try ring
    rw [key]
    exact h3

end

end Horizon
