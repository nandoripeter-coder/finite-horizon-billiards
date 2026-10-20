/-
  Disjointness of the scatterers.

  `Geometry.lean` proves that every line of a certified direction meets a ball.  That is only half
  of "finite-horizon billiard table": the balls must also be pairwise disjoint, or they are not
  scatterers at all.  Until now that half was discharged by exact rational arithmetic in Python
  (`code/certify_candidate.py`), outside the kernel.  This file brings it in.

  The obstacle is that the family is infinite -- the balls times all of Z^3 -- so it cannot be
  checked by enumeration.  It reduces to a finite check in two steps.

  * **Near translates.**  For `n` in the 27 neighbours, `sepOk` compares two integers.  With
    centres over the common denominator `D` and radii `rn/rd`, the separation
    `|c1 - c2 - D n| / D > rn1/rd1 + rn2/rd2` clears to
    `(rn1 rd2 + rn2 rd1)^2 D^2 < |c1 - c2 - D n|^2 (rd1 rd2)^2`, all integers, no square root.

  * **Far translates.**  For everything else the check is unnecessary, not merely expensive.  Each
    centre coordinate lies in `[0, D)`, so if some `|n_k| >= 2` then that coordinate of
    `c1 - c2 - D n` exceeds `D` in absolute value, the centres are more than `1` apart, and the
    radii sum to at most `1` because each is at most `1/2` (`smallR`).  Both facts are checked,
    not assumed: `inCell` and `smallR` are decided over the data alongside `disjointOk`.

  The finite check is a plain double loop over the ball list crossed with the 27 neighbours --
  19 x 19 x 27 = 9747 integer comparisons for the configuration of `Data.lean`, and 27 x 27 x 27
  for the symmetric one of `DataSym.lean`.  An upper-triangular
  loop would halve it, but the extraction of "every pair was checked" from a triangular recursion
  is an induction, whereas from `List.all` it is three applications of `List.all_eq_true`.  Kernel
  time is the cheaper resource here; that was the same trade as the quadtree in layer 1.
-/

import Horizon.Geometry
import Horizon.Data

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-! ### The finite check -/

/-- The 27 integer vectors with entries in `{-1, 0, 1}`. -/
def nbrs : List V3 :=
  ([-1, 0, 1] : List Int).flatMap fun x =>
    ([-1, 0, 1] : List Int).flatMap fun y =>
      ([-1, 0, 1] : List Int).map fun z => (⟨x, y, z⟩ : V3)

/-- `D` times the displacement from ball `b2` translated by `n` to ball `b1`. -/
def sep (D : Int) (b1 b2 : Ball) (n : V3) : V3 :=
  ⟨b1.c.x - b2.c.x - D * n.x, b1.c.y - b2.c.y - D * n.y, b1.c.z - b2.c.z - D * n.z⟩

/-- The separation test, denominators cleared: `|sep|^2 (rd1 rd2)^2 > (rn1 rd2 + rn2 rd1)^2 D^2`
is exactly `dist > r1 + r2`, in integers. -/
def sepOk (D : Int) (b1 b2 : Ball) (n : V3) : Bool :=
  decide ((b1.rn * b2.rd + b2.rn * b1.rd) ^ 2 * (D * D)
    < dot (sep D b1 b2 n) (sep D b1 b2 n) * (b1.rd * b2.rd) ^ 2)

/-- Every centre coordinate is in `[0, D)`: the balls are indexed by one period. -/
def inCell (D : Int) (b : Ball) : Bool :=
  decide (0 ≤ b.c.x ∧ b.c.x < D ∧ 0 ≤ b.c.y ∧ b.c.y < D ∧ 0 ≤ b.c.z ∧ b.c.z < D)

/-- The radius is positive and at most `1/2`. -/
def smallR (b : Ball) : Bool := decide (0 < b.rn ∧ 0 < b.rd ∧ 2 * b.rn ≤ b.rd)

/-- Every ordered pair of balls, against every one of the 27 neighbouring translates.  The one
excluded case is a ball against itself untranslated. -/
def disjointOk (D : Int) (balls : List Ball) : Bool :=
  balls.all fun b1 => balls.all fun b2 => nbrs.all fun n =>
    (b1.c == b2.c && n == (⟨0, 0, 0⟩ : V3)) || sepOk D b1 b2 n

/-- Entries sharing a centre share a radius.  The guard above excuses a ball from being tested
against itself, and identifies "itself" by its centre; without this check two *different* balls
could share a centre and slip through, giving a family with two concentric members.  This is
the same trap as `torus_dmin` returning a healthy minimum over 53 superimposed pairs. -/
def centresOk (balls : List Ball) : Bool :=
  balls.all fun b1 => balls.all fun b2 =>
    (b1.c != b2.c) || (b1.rn == b2.rn && b1.rd == b2.rd)

/-! ### Bridging to real distances -/

lemma mem_nbrs {n : V3} (hx : -1 ≤ n.x ∧ n.x ≤ 1) (hy : -1 ≤ n.y ∧ n.y ≤ 1)
    (hz : -1 ≤ n.z ∧ n.z ≤ 1) : n ∈ nbrs := by
  obtain ⟨x, y, z⟩ := n
  simp only at hx hy hz
  have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  have hz' : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hx' with h|h|h <;> rcases hy' with h'|h'|h' <;> rcases hz' with h''|h''|h'' <;>
    subst h <;> subst h' <;> subst h'' <;> decide

lemma norm_toE_sq (w : V3) : ‖w.toE‖ ^ 2 = ((dot w w : Int) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toE]

/-- The distance between two configuration centres is `|sep| / D`. -/
lemma dist_sep {D : Int} (hD : 0 < D) (b1 b2 : Ball) (N1 N2 : V3) :
    dist ((D : ℝ)⁻¹ • b1.c.toE + N1.toE) ((D : ℝ)⁻¹ • b2.c.toE + N2.toE)
      = ‖(sep D b1 b2 ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩).toE‖ / D := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hkey : ((D : ℝ)⁻¹ • b1.c.toE + N1.toE) - ((D : ℝ)⁻¹ • b2.c.toE + N2.toE)
      = (D : ℝ)⁻¹ • (sep D b1 b2 ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩).toE := by
    ext i; fin_cases i <;> · simp [V3.toE, sep]; field_simp; ring
  rw [dist_eq_norm, hkey, norm_smul]
  simp [abs_of_pos hD0, div_eq_inv_mul]

lemma radii_le_half {b : Ball} (h : smallR b = true) :
    (b.rn : ℝ) / b.rd ≤ 1 / 2 ∧ 0 < (b.rn : ℝ) ∧ 0 < (b.rd : ℝ) := by
  simp only [smallR, decide_eq_true_eq] at h
  obtain ⟨hn, hd, hs⟩ := h
  have hnR : (0:ℝ) < b.rn := by exact_mod_cast hn
  have hdR : (0:ℝ) < b.rd := by exact_mod_cast hd
  have hsR : 2 * (b.rn : ℝ) ≤ (b.rd : ℝ) := by exact_mod_cast hs
  exact ⟨by rw [div_le_div_iff₀ hdR (by norm_num)]; linarith, hnR, hdR⟩

/-! ### The two cases -/

lemma sq_big {D a b m : Int} (hD : 0 < D) (ha : 0 ≤ a) (ha' : a < D) (hb : 0 ≤ b) (hb' : b < D)
    (hm : m ≤ -2 ∨ 2 ≤ m) : D * D < (a - b - D * m) * (a - b - D * m) := by
  have hD1 : (0:Int) ≤ D + 1 := by omega
  rcases hm with h | h
  · have hDm : D * m ≤ D * (-2) := mul_le_mul_of_nonneg_left h hD.le
    have ht : D + 1 ≤ a - b - D * m := by linarith
    nlinarith [mul_self_le_mul_self hD1 ht]
  · have hDm : D * 2 ≤ D * m := mul_le_mul_of_nonneg_left h hD.le
    have ht : D + 1 ≤ -(a - b - D * m) := by linarith
    nlinarith [mul_self_le_mul_self hD1 ht]

/-- Far translates: outside the 27 neighbours the centres are more than `D` apart, before
dividing by `D` -- so more than `1` apart on the torus scale. -/
lemma dot_sep_big {D : Int} (hD : 0 < D) {b1 b2 : Ball} {n : V3}
    (hc1 : inCell D b1 = true) (hc2 : inCell D b2 = true) (hn : n ∉ nbrs) :
    D * D < dot (sep D b1 b2 n) (sep D b1 b2 n) := by
  simp only [inCell, decide_eq_true_eq] at hc1 hc2
  obtain ⟨hx1, hx1', hy1, hy1', hz1, hz1'⟩ := hc1
  obtain ⟨hx2, hx2', hy2, hy2', hz2, hz2'⟩ := hc2
  have hcase : ¬(-1 ≤ n.x ∧ n.x ≤ 1) ∨ ¬(-1 ≤ n.y ∧ n.y ≤ 1) ∨ ¬(-1 ≤ n.z ∧ n.z ≤ 1) := by
    by_contra hc
    push Not at hc
    exact hn (mem_nbrs hc.1 hc.2.1 hc.2.2)
  simp only [sep, dot]
  rcases hcase with h | h | h
  · have hm : n.x ≤ -2 ∨ 2 ≤ n.x := by omega
    nlinarith [sq_big hD hx1 hx1' hx2 hx2' hm,
      mul_self_nonneg (b1.c.y - b2.c.y - D * n.y), mul_self_nonneg (b1.c.z - b2.c.z - D * n.z)]
  · have hm : n.y ≤ -2 ∨ 2 ≤ n.y := by omega
    nlinarith [sq_big hD hy1 hy1' hy2 hy2' hm,
      mul_self_nonneg (b1.c.x - b2.c.x - D * n.x), mul_self_nonneg (b1.c.z - b2.c.z - D * n.z)]
  · have hm : n.z ≤ -2 ∨ 2 ≤ n.z := by omega
    nlinarith [sq_big hD hz1 hz1' hz2 hz2' hm,
      mul_self_nonneg (b1.c.x - b2.c.x - D * n.x), mul_self_nonneg (b1.c.y - b2.c.y - D * n.y)]

/-- **Near translates.**  The integer test is a strict separation. -/
lemma dist_gt_of_sepOk {D : Int} (hD : 0 < D) {b1 b2 : Ball} {n : V3}
    (hs1 : smallR b1 = true) (hs2 : smallR b2 = true) (h : sepOk D b1 b2 n = true)
    (N1 N2 : V3) (hn : n = ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩) :
    (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd
      < dist ((D : ℝ)⁻¹ • b1.c.toE + N1.toE) ((D : ℝ)⁻¹ • b2.c.toE + N2.toE) := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨-, hn1, hd1⟩ := radii_le_half hs1
  obtain ⟨-, hn2, hd2⟩ := radii_le_half hs2
  simp only [sepOk, decide_eq_true_eq] at h
  rw [dist_sep hD, ← hn]
  set w := sep D b1 b2 n with hw
  have hsq : ‖w.toE‖ ^ 2 = ((dot w w : Int) : ℝ) := norm_toE_sq w
  have hR : ((b1.rn : ℝ) * b2.rd + (b2.rn : ℝ) * b1.rd) ^ 2 * ((D:ℝ) * D)
      < ‖w.toE‖ ^ 2 * ((b1.rd : ℝ) * b2.rd) ^ 2 := by
    rw [hsq]; exact_mod_cast h
  rw [div_add_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), div_lt_div_iff₀ (by positivity) hD0]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  nlinarith [hR, hd1, hd2, hn1, hn2]

/-- **Far translates.**  Beyond the neighbours the separation is more than `1`, and the radii
sum to at most `1`. -/
lemma dist_gt_of_far {D : Int} (hD : 0 < D) {b1 b2 : Ball} {n : V3}
    (hc1 : inCell D b1 = true) (hc2 : inCell D b2 = true)
    (hs1 : smallR b1 = true) (hs2 : smallR b2 = true) (hnb : n ∉ nbrs)
    (N1 N2 : V3) (hn : n = ⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩) :
    (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd
      < dist ((D : ℝ)⁻¹ • b1.c.toE + N1.toE) ((D : ℝ)⁻¹ • b2.c.toE + N2.toE) := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨hh1, -, -⟩ := radii_le_half hs1
  obtain ⟨hh2, -, -⟩ := radii_le_half hs2
  rw [dist_sep hD, ← hn]
  set w := sep D b1 b2 n with hw
  have hbig : D * D < dot w w := dot_sep_big hD hc1 hc2 hnb
  have hbigR : ((D:ℝ)) * D < ‖w.toE‖ ^ 2 := by rw [norm_toE_sq w]; exact_mod_cast hbig
  have hgt : (D:ℝ) < ‖w.toE‖ := by nlinarith [norm_nonneg w.toE, hD0]
  rw [lt_div_iff₀ hD0]
  nlinarith [hh1, hh2, hD0]

/-! ### Soundness of the finite check -/

/-- **The reduction.**  The three decided facts imply the infinite statement: any two distinct
scatterers of the periodic family are strictly separated. -/
theorem disjoint_sound {D : Int} (hD : 0 < D) {balls : List Ball}
    (hcell : balls.all (inCell D) = true) (hsm : balls.all smallR = true)
    (hdisj : disjointOk D balls = true)
    {b1 b2 : Ball} (h1 : b1 ∈ balls) (h2 : b2 ∈ balls) (N1 N2 : V3)
    (hne : ¬ (b1.c = b2.c ∧ N1 = N2)) :
    (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd
      < dist ((D : ℝ)⁻¹ • b1.c.toE + N1.toE) ((D : ℝ)⁻¹ • b2.c.toE + N2.toE) := by
  have hc1 := List.all_eq_true.mp hcell b1 h1
  have hc2 := List.all_eq_true.mp hcell b2 h2
  have hs1 := List.all_eq_true.mp hsm b1 h1
  have hs2 := List.all_eq_true.mp hsm b2 h2
  by_cases hnb : (⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩ : V3) ∈ nbrs
  · simp only [disjointOk] at hdisj
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hdisj b1 h1) b2 h2
    have hsep := List.all_eq_true.mp hall _ hnb
    simp only [Bool.or_eq_true] at hsep
    rcases hsep with hz | hok
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, V3.mk.injEq] at hz
      refine hne ⟨hz.1, ?_⟩
      obtain ⟨a, b, c⟩ := N1
      obtain ⟨d, e, f⟩ := N2
      simp only [V3.mk.injEq] at hz ⊢
      omega
    · exact dist_gt_of_sepOk hD hs1 hs2 hok N1 N2 rfl
  · exact dist_gt_of_far hD hc1 hc2 hs1 hs2 hnb N1 N2 rfl

/-! ### The configuration of `Data.lean` -/

theorem cells_ok : balls.all (inCell D) = true := by decide

theorem small_ok : balls.all smallR = true := by decide

theorem centres_ok : centresOk balls = true := by decide

set_option maxHeartbeats 8000000 in
/-- 19 x 19 x 27 = 9747 integer comparisons, kernel-checked. -/
theorem disjoint_ok : disjointOk D balls = true := by decide

/-- **The scatterers are pairwise disjoint.**  Any two *distinct* members of the `ℤ³`-periodic
family are strictly separated: the distance between their centres exceeds the sum of the radii,
so not even the closed balls meet.  Distinctness is as pairs, which is what makes the statement
say what it appears to say -- see `centresOk`. -/
theorem config_disjoint {x y : E × ℝ} (hx : x ∈ Config D balls) (hy : y ∈ Config D balls)
    (hne : x ≠ y) : x.2 + y.2 < dist x.1 y.1 := by
  obtain ⟨b1, hb1, N1, rfl⟩ := hx
  obtain ⟨b2, hb2, N2, rfl⟩ := hy
  refine disjoint_sound (by decide) cells_ok small_ok disjoint_ok hb1 hb2 N1 N2 ?_
  rintro ⟨hc, hN⟩
  refine hne ?_
  have hr := List.all_eq_true.mp
    (List.all_eq_true.mp (by simpa only [centresOk] using centres_ok) b1 hb1) b2 hb2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with h | ⟨hn, hd⟩
  · exact absurd hc h
  · rw [hc, hN, hn, hd]

-- The trusted base.  No `sorryAx`, and no `Lean.ofReduceBool`: the comparisons are kernel
-- reductions, not compiled evaluation.
#print axioms config_disjoint

/-! ### Negative controls

`inCell` is what makes the 27-neighbour window sufficient, and it is the subtle hypothesis: drop
it and the conclusion is false.  Two balls whose centres are five periods apart pass every near
test, and coincide under a translate the window never reaches. -/

example :
    ¬ (∀ (D : Int) (balls : List Ball), 0 < D → disjointOk D balls = true →
        ∀ b1 ∈ balls, ∀ b2 ∈ balls, ∀ N1 N2 : V3, ¬ (b1.c = b2.c ∧ N1 = N2) →
          (b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd
            < dist ((D : ℝ)⁻¹ • b1.c.toE + N1.toE) ((D : ℝ)⁻¹ • b2.c.toE + N2.toE)) := by
  intro h
  have hd := h 1 [⟨⟨0,0,0⟩, 1, 10⟩, ⟨⟨5,0,0⟩, 1, 10⟩] (by norm_num) (by decide)
      ⟨⟨0,0,0⟩, 1, 10⟩ (by simp) ⟨⟨5,0,0⟩, 1, 10⟩ (by simp) ⟨0,0,0⟩ ⟨-5,0,0⟩ (by decide)
  have hsame : ((1:Int) : ℝ)⁻¹ • (⟨0,0,0⟩ : V3).toE + (⟨0,0,0⟩ : V3).toE
      = ((1:Int) : ℝ)⁻¹ • (⟨5,0,0⟩ : V3).toE + (⟨-5,0,0⟩ : V3).toE := by
    ext i; fin_cases i <;> simp [V3.toE]
  rw [hsame, dist_self] at hd
  norm_num at hd

-- And the test can fail: shrink one radius denominator and the FCC pair collides.
example : disjointOk D (⟨⟨0, 0, 0⟩, 707, 1000⟩ :: balls.tail) = false := by decide

end

end Horizon
