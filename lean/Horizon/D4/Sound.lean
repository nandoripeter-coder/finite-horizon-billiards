/-
  d = 4, layer 2: what `checkDir` means.

  `checkDir_sound`: if `checkDir D balls d = true`, then EVERY line of ℝ⁴ with direction `d.p` meets
  an open ball of the ℤ⁴-periodic configuration `Config D balls`.

  The argument, in four steps, none of which uses the shape of the table:
  1. `decomp`: `det [p | W] ≠ 0` makes `p, w0, w1, w2` a real basis (explicit Cramer), so a line
     through `q` is `W s' + ℝ p`; subtracting `W ⌊s'⌋ ∈ ℤ⁴` moves `s'` into `[0,1)³` -- an integer
     translation of the line, under which the configuration is invariant.
  2. `walk_sound`: the octree tiles `[0,1]³`, so `s` lies in some accepted leaf box.
  3. `box_mem3`: the set of `s` whose line passes strictly within `r` of a fixed centre is the
     preimage of an open ball under an affine map, hence convex; 8 corners give the box.
  4. `corner_sound`: the checker's integer inequality is `rd² (|p|²|V|² − (V·p)²) < |p|² rn² L²` with
     `V = L (W s − centre)`, i.e. `‖π_p (W s − centre)‖ < rn / rd` (Lagrange), and
     `line_meets` turns that into a point of the line inside the ball.
-/

import Horizon.D4.Check
import Mathlib.Analysis.InnerProductSpace.PiL2
import Horizon.Convexity

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

/-- Ambient space. -/
abbrev E := EuclideanSpace ℝ (Fin 4)

/-- An integer vector as a point of `E`. -/
def V4.toE (v : V4) : E := WithLp.toLp 2 ![(v.a : ℝ), (v.b : ℝ), (v.c : ℝ), (v.d : ℝ)]

@[simp] lemma V4.toE_0 (v : V4) : v.toE 0 = v.a := rfl
@[simp] lemma V4.toE_1 (v : V4) : v.toE 1 = v.b := rfl
@[simp] lemma V4.toE_2 (v : V4) : v.toE 2 = v.c := rfl
@[simp] lemma V4.toE_3 (v : V4) : v.toE 3 = v.d := rfl

lemma inner_toE (u v : V4) : ⟪u.toE, v.toE⟫ = ((dot u v : Int) : ℝ) := by
  simp [V4.toE, dot, PiLp.inner_apply, Fin.sum_univ_four]
  push_cast
  ring

/-- Integer vector addition. -/
def V4.add (u v : V4) : V4 := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩

lemma V4.toE_add (u v : V4) : (u.add v).toE = u.toE + v.toE := by
  ext i; fin_cases i <;> simp [V4.add]

/-! ### Projection along `p` and lines -/

/-- Orthogonal projection along `p`. -/
def projP (p w : E) : E := w - (⟪w, p⟫ / ⟪p, p⟫) • p

lemma projP_add (p x y : E) : projP p (x + y) = projP p x + projP p y := by
  simp only [projP, inner_add_left, add_div, add_smul]; abel

lemma projP_smul (p : E) (t : ℝ) (x : E) : projP p (t • x) = t • projP p x := by
  simp only [projP, real_inner_smul_left, smul_sub, smul_smul, mul_div_assoc]

lemma projP_neg (p x : E) : projP p (-x) = -projP p x := by
  simpa using projP_smul p (-1) x

lemma projP_sub (p x y : E) : projP p (x - y) = projP p x - projP p y := by
  rw [sub_eq_add_neg, projP_add, projP_neg, ← sub_eq_add_neg]

lemma projP_self {p : E} (hp : ⟪p, p⟫ ≠ 0) : projP p p = 0 := by
  rw [projP, div_self hp, one_smul, sub_self]

lemma norm_projP_sq {p : E} (hp : ⟪p, p⟫ ≠ 0) (y : E) :
    ‖projP p y‖ ^ 2 = ⟪y, y⟫ - ⟪y, p⟫ ^ 2 / ⟪p, p⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [projP, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p y]
  field_simp
  ring

/-- **A line meets a ball if the projected point is in the projected disk.** -/
lemma line_meets {p : E} (hp : ⟪p, p⟫ ≠ 0) {q z : E} {r : ℝ} (h : ‖projP p (q - z)‖ < r) :
    ∃ t : ℝ, dist (q + t • p) z < r := by
  refine ⟨-(⟪q - z, p⟫ / ⟪p, p⟫), ?_⟩
  have : q + (-(⟪q - z, p⟫ / ⟪p, p⟫)) • p - z = projP p (q - z) := by
    simp only [projP, neg_smul]; abel
  rw [dist_eq_norm, this]
  exact h

/-! ### The configuration -/

/-- `W s = s0 w0 + s1 w1 + s2 w2` for real `s`. -/
def pt (w0 w1 w2 : V4) (s0 s1 s2 : ℝ) : E := s0 • w0.toE + s1 • w1.toE + s2 • w2.toE

/-- Ball centre `c / D + n`. -/
def cen (D : Int) (b : Ball) (n : V4) : E := ((D : ℝ)⁻¹) • b.c.toE + n.toE

/-- The ℤ⁴-periodic configuration: centres `c/D + n`, radius `rn/rd`. -/
def Config (D : Int) (balls : List Ball) : Set (E × ℝ) :=
  {x | ∃ b ∈ balls, ∃ n : V4, x = (cen D b n, (b.rn : ℝ) / b.rd)}

/-! ### Step 4: one corner -/

/-- The integer vector `V` of `cornerOk`. -/
def cornerV (D : Int) (w0 w1 w2 : V4) (b : Ball) (m0 m1 m2 twoK s0 s1 s2 : Int) : V4 :=
  let L := D * twoK
  let ws := comb w0 w1 w2 s0 s1 s2
  let wm := comb w0 w1 w2 m0 m1 m2
  ⟨D * ws.a - (twoK * b.c.a + L * wm.a), D * ws.b - (twoK * b.c.b + L * wm.b),
   D * ws.c - (twoK * b.c.c + L * wm.c), D * ws.d - (twoK * b.c.d + L * wm.d)⟩

lemma cornerOk_eq (D : Int) (p w0 w1 w2 : V4) (b : Ball) (m0 m1 m2 twoK s0 s1 s2 : Int) :
    cornerOk D p w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2 =
      decide (b.rd * b.rd * (dot p p * dot (cornerV D w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2)
          (cornerV D w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2)
        - dot (cornerV D w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2) p
          * dot (cornerV D w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2) p)
        < dot p p * (b.rn * b.rn) * ((D * twoK) * (D * twoK))) := rfl

lemma cornerV_toE {D twoK : Int} (hD : 0 < D) (ht : 0 < twoK) (w0 w1 w2 : V4) (b : Ball)
    (m0 m1 m2 s0 s1 s2 : Int) :
    (cornerV D w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2).toE
      = ((D * twoK : Int) : ℝ) • (pt w0 w1 w2 ((s0 : ℝ) / twoK) ((s1 : ℝ) / twoK) ((s2 : ℝ) / twoK)
          - cen D b (comb w0 w1 w2 m0 m1 m2)) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have ht' : (twoK : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  ext i; fin_cases i <;>
    simp [cornerV, comb, pt, cen, V4.toE] <;> field_simp <;> ring

/-- **One corner.**  An accepted corner is strictly within `rn/rd` of the centre, along `p`. -/
lemma corner_sound {D twoK : Int} (hD : 0 < D) (ht : 0 < twoK) {p : V4} (hp : 0 < dot p p)
    (w0 w1 w2 : V4) {b : Ball} (hrd : 0 < b.rd) (hrn : 0 ≤ b.rn) (m0 m1 m2 s0 s1 s2 : Int)
    (h : cornerOk D p w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2 = true) :
    ‖projP p.toE (pt w0 w1 w2 ((s0 : ℝ) / twoK) ((s1 : ℝ) / twoK) ((s2 : ℝ) / twoK)
        - cen D b (comb w0 w1 w2 m0 m1 m2))‖ < (b.rn : ℝ) / b.rd := by
  set V := cornerV D w0 w1 w2 b m0 m1 m2 twoK s0 s1 s2 with hV
  set y := pt w0 w1 w2 ((s0 : ℝ) / twoK) ((s1 : ℝ) / twoK) ((s2 : ℝ) / twoK)
    - cen D b (comb w0 w1 w2 m0 m1 m2) with hy
  rw [cornerOk_eq, decide_eq_true_eq] at h
  have hL : (0 : ℝ) < ((D * twoK : Int) : ℝ) := by exact_mod_cast mul_pos hD ht
  have hpp : (0 : ℝ) < ⟪p.toE, p.toE⟫ := by rw [inner_toE]; exact_mod_cast hp
  have hrd' : (0 : ℝ) < b.rd := by exact_mod_cast hrd
  have hrn' : (0 : ℝ) ≤ b.rn := by exact_mod_cast hrn
  -- the real inequality, `V` replaced by `L • y`
  have hVy : V.toE = ((D * twoK : Int) : ℝ) • y := cornerV_toE hD ht w0 w1 w2 b m0 m1 m2 s0 s1 s2
  have hR : (b.rd : ℝ) * b.rd * (⟪p.toE, p.toE⟫ * ⟪V.toE, V.toE⟫ - ⟪V.toE, p.toE⟫ * ⟪V.toE, p.toE⟫)
      < ⟪p.toE, p.toE⟫ * ((b.rn : ℝ) * b.rn) * (((D * twoK : Int) : ℝ) * ((D * twoK : Int) : ℝ)) := by
    simp only [inner_toE]; push_cast at h ⊢; exact_mod_cast h
  set L : ℝ := ((D * twoK : Int) : ℝ)
  rw [hVy] at hR
  simp only [real_inner_smul_left, real_inner_smul_right] at hR
  -- ‖π y‖² = ⟪y,y⟫ − ⟪y,p⟫²/⟪p,p⟫
  have hn := norm_projP_sq hpp.ne' y
  have hsq : ‖projP p.toE y‖ ^ 2 < ((b.rn : ℝ) / b.rd) ^ 2 := by
    rw [hn, div_pow, lt_div_iff₀ (by positivity)]
    have h2 : 0 < (b.rd : ℝ) * b.rd * (⟪p.toE, p.toE⟫ * (L * L)) := by positivity
    have key : (b.rd : ℝ) * b.rd * (⟪p.toE, p.toE⟫ * (L * L))
        * ((⟪y, y⟫ - ⟪y, p.toE⟫ ^ 2 / ⟪p.toE, p.toE⟫) * (b.rd : ℝ) ^ 2)
        < (b.rd : ℝ) * b.rd * (⟪p.toE, p.toE⟫ * (L * L)) * (b.rn : ℝ) ^ 2 := by
      have e : (⟪y, y⟫ - ⟪y, p.toE⟫ ^ 2 / ⟪p.toE, p.toE⟫)
          = (⟪p.toE, p.toE⟫ * ⟪y, y⟫ - ⟪y, p.toE⟫ * ⟪y, p.toE⟫) / ⟪p.toE, p.toE⟫ := by
        field_simp
      rw [e]
      have : (b.rd : ℝ) * b.rd * (⟪p.toE, p.toE⟫ * (L * (L * ⟪y, y⟫))
          - L * ⟪y, p.toE⟫ * (L * ⟪y, p.toE⟫)) < ⟪p.toE, p.toE⟫ * (b.rn * b.rn) * (L * L) := hR
      have hrd2 : (0 : ℝ) < (b.rd : ℝ) ^ 2 := by positivity
      field_simp
      nlinarith [this, hrd2, hpp]
    exact lt_of_mul_lt_mul_left key h2.le
  exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg hrn' hrd'.le) hsq

/-! ### Step 3: convexity -/

lemma affine_mem {S : Set E} (hS : Convex ℝ S) (U c : E) {t0 t1 t : ℝ}
    (h0 : t0 • U + c ∈ S) (h1 : t1 • U + c ∈ S) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    t • U + c ∈ S := by
  rcases eq_or_lt_of_le (ht0.trans ht1) with h | h
  · have : t = t0 := le_antisymm (h ▸ ht1) ht0
    simpa [this] using h0
  · set l : ℝ := (t - t0) / (t1 - t0) with hl
    have hpos : 0 < t1 - t0 := sub_pos.2 h
    have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 ht0) hpos.le
    have hl1 : l ≤ 1 := (div_le_one hpos).2 (by linarith)
    have hcomb : (1 - l) * t0 + l * t1 = t := by rw [hl]; field_simp; ring
    have key : t • U + c = (1 - l) • (t0 • U + c) + l • (t1 • U + c) := by
      rw [← hcomb]; module
    rw [key]
    exact hS h0 h1 (by linarith) hl0 (by ring)

/-- **Eight corners give the box**, for the affine map `(a,b,c) ↦ a U + b V + c W + K`. -/
lemma box_mem3 {S : Set E} (hS : Convex ℝ S) (U V W K : E) {a0 a1 b0 b1 c0 c1 a b c : ℝ}
    (hc : ∀ x ∈ ({a0, a1} : Set ℝ), ∀ y ∈ ({b0, b1} : Set ℝ), ∀ z ∈ ({c0, c1} : Set ℝ),
      x • U + y • V + z • W + K ∈ S)
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1) (hc0 : c0 ≤ c) (hc1 : c ≤ c1) :
    a • U + b • V + c • W + K ∈ S := by
  -- sweep `a` on the four edges, then `b`, then `c`
  have ea : ∀ y ∈ ({b0, b1} : Set ℝ), ∀ z ∈ ({c0, c1} : Set ℝ), a • U + y • V + z • W + K ∈ S := by
    intro y hy z hz
    have h0 := hc a0 (by simp) y hy z hz
    have h1 := hc a1 (by simp) y hy z hz
    have := affine_mem hS U (y • V + z • W + K) (t0 := a0) (t1 := a1) (t := a)
      (by simpa [add_assoc] using h0) (by simpa [add_assoc] using h1) ha0 ha1
    simpa [add_assoc] using this
  have eb : ∀ z ∈ ({c0, c1} : Set ℝ), a • U + b • V + z • W + K ∈ S := by
    intro z hz
    have h0 := ea b0 (by simp) z hz
    have h1 := ea b1 (by simp) z hz
    have := affine_mem hS V (a • U + z • W + K) (t0 := b0) (t1 := b1) (t := b)
      (by convert h0 using 1; abel) (by convert h1 using 1; abel) hb0 hb1
    convert this using 1; abel
  have h0 := eb c0 (by simp)
  have h1 := eb c1 (by simp)
  have := affine_mem hS W (a • U + b • V + K) (t0 := c0) (t1 := c1) (t := c)
    (by convert h0 using 1; abel) (by convert h1 using 1; abel) hc0 hc1
  convert this using 1; abel

/-- `π_p (W s − z)` as an affine function of `s`. -/
lemma projP_pt_sub (p : E) (w0 w1 w2 : V4) (s0 s1 s2 : ℝ) (z : E) :
    projP p (pt w0 w1 w2 s0 s1 s2 - z)
      = s0 • projP p w0.toE + s1 • projP p w1.toE + s2 • projP p w2.toE + projP p (-z) := by
  rw [pt, sub_eq_add_neg, projP_add, projP_add, projP_add, projP_smul, projP_smul, projP_smul]

/-! ### Step 2: the octree -/

/-- `balls[i]? = some b` puts `b` in `balls`. -/
lemma mem_of_getElem? {balls : List Ball} {i : Nat} {b : Ball} (h : balls[i]? = some b) :
    b ∈ balls := List.mem_of_getElem? h

/-- The leaf case, from the 8 corners to every point of the box. -/
lemma leaf_sound {D twoK : Int} (hD : 0 < D) (ht : 0 < twoK) {p : V4} (hp : 0 < dot p p)
    (w0 w1 w2 : V4) {b : Ball} (hrd : 0 < b.rd) (hrn : 0 ≤ b.rn) {m0 m1 m2 l0 l1 l2 : Int}
    (h : leafOk D p w0 w1 w2 b m0 m1 m2 twoK l0 l1 l2 = true) {s0 s1 s2 : ℝ}
    (h0 : (l0 : ℝ) ≤ s0 * twoK) (h0' : s0 * twoK ≤ l0 + 1)
    (h1 : (l1 : ℝ) ≤ s1 * twoK) (h1' : s1 * twoK ≤ l1 + 1)
    (h2 : (l2 : ℝ) ≤ s2 * twoK) (h2' : s2 * twoK ≤ l2 + 1) :
    ‖projP p.toE (pt w0 w1 w2 s0 s1 s2 - cen D b (comb w0 w1 w2 m0 m1 m2))‖
      < (b.rn : ℝ) / b.rd := by
  have htR : (0 : ℝ) < twoK := by exact_mod_cast ht
  simp only [leafOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨c000, c001⟩, c010⟩, c011⟩, c100⟩, c101⟩, c110⟩, c111⟩ := h
  set z := cen D b (comb w0 w1 w2 m0 m1 m2)
  set r : ℝ := (b.rn : ℝ) / b.rd
  have key : ∀ (x y u : Int), cornerOk D p w0 w1 w2 b m0 m1 m2 twoK x y u = true →
      ((x : ℝ) / twoK) • projP p.toE w0.toE + ((y : ℝ) / twoK) • projP p.toE w1.toE
        + ((u : ℝ) / twoK) • projP p.toE w2.toE + projP p.toE (-z) ∈ Metric.ball (0 : E) r := by
    intro x y u hc
    have := corner_sound hD ht hp w0 w1 w2 hrd hrn m0 m1 m2 x y u hc
    rw [projP_pt_sub] at this
    simpa [Metric.mem_ball, dist_zero_right] using this
  have hmem := box_mem3 (convex_ball (0 : E) r) (projP p.toE w0.toE) (projP p.toE w1.toE)
    (projP p.toE w2.toE) (projP p.toE (-z))
    (a0 := (l0 : ℝ) / twoK) (a1 := ((l0 + 1 : Int) : ℝ) / twoK)
    (b0 := (l1 : ℝ) / twoK) (b1 := ((l1 + 1 : Int) : ℝ) / twoK)
    (c0 := (l2 : ℝ) / twoK) (c1 := ((l2 + 1 : Int) : ℝ) / twoK) (a := s0) (b := s1) (c := s2)
    (by
      intro x hx y hy u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hu
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hu with rfl | rfl
      · exact key _ _ _ c000
      · exact key _ _ _ c001
      · exact key _ _ _ c010
      · exact key _ _ _ c011
      · exact key _ _ _ c100
      · exact key _ _ _ c101
      · exact key _ _ _ c110
      · exact key _ _ _ c111)
    (by rw [div_le_iff₀ htR]; exact h0) (by rw [le_div_iff₀ htR]; push_cast; exact h0')
    (by rw [div_le_iff₀ htR]; exact h1) (by rw [le_div_iff₀ htR]; push_cast; exact h1')
    (by rw [div_le_iff₀ htR]; exact h2) (by rw [le_div_iff₀ htR]; push_cast; exact h2')
  rw [projP_pt_sub]
  simpa [Metric.mem_ball, dist_zero_right] using hmem

/-- **The octree tiles its box.** Every point of the box `lo/twoK + [0,1/twoK]³` of an accepted
subtree is within `rn/rd` (along `p`) of one of the named, translated ball centres. -/
theorem walk_sound {D : Int} (hD : 0 < D) {balls : List Ball}
    (hb : ∀ b ∈ balls, 0 < b.rd ∧ 0 ≤ b.rn) {p : V4} (hp : 0 < dot p p) (w0 w1 w2 : V4) :
    ∀ (c : Cert) (l0 l1 l2 twoK : Int) (fuel : Nat) (s0 s1 s2 : ℝ),
      walk D balls p w0 w1 w2 c l0 l1 l2 twoK fuel = true → 0 < twoK →
      (l0 : ℝ) ≤ s0 * twoK → s0 * twoK ≤ l0 + 1 →
      (l1 : ℝ) ≤ s1 * twoK → s1 * twoK ≤ l1 + 1 →
      (l2 : ℝ) ≤ s2 * twoK → s2 * twoK ≤ l2 + 1 →
      ∃ b ∈ balls, ∃ m0 m1 m2 : Int,
        ‖projP p.toE (pt w0 w1 w2 s0 s1 s2 - cen D b (comb w0 w1 w2 m0 m1 m2))‖
          < (b.rn : ℝ) / b.rd := by
  intro c
  induction c with
  | leaf i m0 m1 m2 =>
    intro l0 l1 l2 twoK fuel s0 s1 s2 h ht h0 h0' h1 h1' h2 h2'
    simp only [walk] at h
    split at h
    · rename_i b hbi
      have hbm := mem_of_getElem? hbi
      exact ⟨b, hbm, m0, m1, m2, leaf_sound hD ht hp w0 w1 w2 (hb b hbm).1 (hb b hbm).2 h
        h0 h0' h1 h1' h2 h2'⟩
    · exact absurd h (by simp)
  | node c000 c001 c010 c011 c100 c101 c110 c111 i000 i001 i010 i011 i100 i101 i110 i111 =>
    intro l0 l1 l2 twoK fuel s0 s1 s2 h ht h0 h0' h1 h1' h2 h2'
    cases fuel with
    | zero => simp [walk] at h
    | succ n =>
      simp only [walk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨k000, k001⟩, k010⟩, k011⟩, k100⟩, k101⟩, k110⟩, k111⟩ := h
      have ht2 : (0 : Int) < 2 * twoK := by omega
      -- in each coordinate, the point is in the lower or the upper half
      have half : ∀ (l : Int) (s : ℝ), (l : ℝ) ≤ s * twoK → s * twoK ≤ l + 1 →
          ((((2 * l : Int) : ℝ) ≤ s * ((2 * twoK : Int) : ℝ) ∧
              s * ((2 * twoK : Int) : ℝ) ≤ ((2 * l : Int) : ℝ) + 1) ∨
           (((2 * l + 1 : Int) : ℝ) ≤ s * ((2 * twoK : Int) : ℝ) ∧
              s * ((2 * twoK : Int) : ℝ) ≤ ((2 * l + 1 : Int) : ℝ) + 1)) := by
        intro l s hl hl'
        push_cast
        by_cases hc : s * (2 * (twoK : ℝ)) ≤ 2 * l + 1
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
      rcases half l0 s0 h0 h0' with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases half l1 s1 h1 h1' with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rcases half l2 s2 h2 h2' with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact i000 _ _ _ _ _ _ _ _ k000 ht2 a a' b b' e e'
      · exact i001 _ _ _ _ _ _ _ _ k001 ht2 a a' b b' e e'
      · exact i010 _ _ _ _ _ _ _ _ k010 ht2 a a' b b' e e'
      · exact i011 _ _ _ _ _ _ _ _ k011 ht2 a a' b b' e e'
      · exact i100 _ _ _ _ _ _ _ _ k100 ht2 a a' b b' e e'
      · exact i101 _ _ _ _ _ _ _ _ k101 ht2 a a' b b' e e'
      · exact i110 _ _ _ _ _ _ _ _ k110 ht2 a a' b b' e e'
      · exact i111 _ _ _ _ _ _ _ _ k111 ht2 a a' b b' e e'

/-! ### Step 1: every point is `t p + W s` -/

/-- Real 4 × 4 determinant with rows `u, v, w, x` (the formula of `det4`). -/
def detR (u v w x : E) : ℝ :=
  u 0 * (v 1 * (w 2 * x 3 - w 3 * x 2) - v 2 * (w 1 * x 3 - w 3 * x 1) + v 3 * (w 1 * x 2 - w 2 * x 1))
  - u 1 * (v 0 * (w 2 * x 3 - w 3 * x 2) - v 2 * (w 0 * x 3 - w 3 * x 0) + v 3 * (w 0 * x 2 - w 2 * x 0))
  + u 2 * (v 0 * (w 1 * x 3 - w 3 * x 1) - v 1 * (w 0 * x 3 - w 3 * x 0) + v 3 * (w 0 * x 1 - w 1 * x 0))
  - u 3 * (v 0 * (w 1 * x 2 - w 2 * x 1) - v 1 * (w 0 * x 2 - w 2 * x 0) + v 2 * (w 0 * x 1 - w 1 * x 0))

lemma det4_cast (u v w x : V4) : ((det4 u v w x : Int) : ℝ) = detR u.toE v.toE w.toE x.toE := by
  simp [det4, det3, detR]

/-- **Cramer.** -/
lemma decomp {p w0 w1 w2 : V4} (hdet : det4 p w0 w1 w2 ≠ 0) (q : E) :
    ∃ t s0 s1 s2 : ℝ, q = t • p.toE + pt w0 w1 w2 s0 s1 s2 := by
  set Δ := detR p.toE w0.toE w1.toE w2.toE
  have hΔ : Δ ≠ 0 := by simp only [Δ]; rw [← det4_cast]; exact_mod_cast hdet
  refine ⟨detR q w0.toE w1.toE w2.toE / Δ, detR p.toE q w1.toE w2.toE / Δ,
    detR p.toE w0.toE q w2.toE / Δ, detR p.toE w0.toE w1.toE q / Δ, ?_⟩
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, pt, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
    simp only [Δ, detR]
    ring

/-- Integer shift: `W s = W (s − ⌊s⌋) + W ⌊s⌋` with `W ⌊s⌋ ∈ ℤ⁴`. -/
lemma pt_floor (w0 w1 w2 : V4) (s0 s1 s2 : ℝ) :
    pt w0 w1 w2 s0 s1 s2 = pt w0 w1 w2 (s0 - ⌊s0⌋) (s1 - ⌊s1⌋) (s2 - ⌊s2⌋)
      + (comb w0 w1 w2 ⌊s0⌋ ⌊s1⌋ ⌊s2⌋).toE := by
  ext i; fin_cases i <;>
  · simp only [pt, comb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, V4.toE_0, V4.toE_1,
      V4.toE_2, V4.toE_3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    push_cast
    ring

lemma cen_add (D : Int) (b : Ball) (n k : V4) : cen D b n + k.toE = cen D b (n.add k) := by
  simp only [cen, V4.toE_add]; abel

/-- **Soundness of the checker.**  Every line of direction `d.p` meets a ball of the configuration. -/
theorem checkDir_sound {D : Int} (hD : 0 < D) {balls : List Ball}
    (hb : ∀ b ∈ balls, 0 < b.rd ∧ 0 ≤ b.rn) {d : Dir} (hp : 0 < dot d.p d.p)
    (h : checkDir D balls d = true) (q : E) :
    ∃ x ∈ Config D balls, ∃ t : ℝ, dist (q + t • d.p.toE) x.1 < x.2 := by
  simp only [checkDir, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hdet, hw⟩ := h
  obtain ⟨t0, s0, s1, s2, hq⟩ := decomp hdet q
  have fr : ∀ s : ℝ, (0 : ℝ) ≤ (s - ⌊s⌋) * ((1 : Int) : ℝ) ∧ (s - ⌊s⌋) * ((1 : Int) : ℝ) ≤ 0 + 1 := by
    intro s; push_cast; constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s]
  obtain ⟨b, hbm, m0, m1, m2, hlt⟩ := walk_sound hD hb hp d.w0 d.w1 d.w2 d.cert 0 0 0 1 64
    (s0 - ⌊s0⌋) (s1 - ⌊s1⌋) (s2 - ⌊s2⌋) hw one_pos
    (by simpa using (fr s0).1) (by simpa using (fr s0).2)
    (by simpa using (fr s1).1) (by simpa using (fr s1).2)
    (by simpa using (fr s2).1) (by simpa using (fr s2).2)
  set n := (comb d.w0 d.w1 d.w2 m0 m1 m2).add (comb d.w0 d.w1 d.w2 ⌊s0⌋ ⌊s1⌋ ⌊s2⌋)
  have hpp : ⟪d.p.toE, d.p.toE⟫ ≠ 0 := by rw [inner_toE]; exact_mod_cast hp.ne'
  refine ⟨(cen D b n, (b.rn : ℝ) / b.rd), ⟨b, hbm, n, rfl⟩, ?_⟩
  apply line_meets hpp
  have : q - cen D b n = t0 • d.p.toE + (pt d.w0 d.w1 d.w2 (s0 - ⌊s0⌋) (s1 - ⌊s1⌋) (s2 - ⌊s2⌋)
      - cen D b (comb d.w0 d.w1 d.w2 m0 m1 m2)) := by
    rw [hq, pt_floor d.w0 d.w1 d.w2 s0 s1 s2, ← cen_add]; abel
  rw [this, projP_add, projP_smul, projP_self hpp, smul_zero, zero_add]
  exact hlt

end

end Horizon.D4
