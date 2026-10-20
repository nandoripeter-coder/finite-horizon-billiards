/-
  Layer 3: closing the gap between the checker's coordinates and actual geometry.

  `checkDir_sound` produces a "site", an expression built from `siteCoords` and a translate index.
  Nothing so far says a site is the projection of an actual ball centre translated by an actual
  lattice vector.  That is `site_eq` below, and with it the covering statement becomes the
  statement about lines:

      line_blocked : for a certified direction, EVERY line of that direction meets a ball
                     of the configuration -- an actual ball of `Config`, at an actual centre
                     `D⁻¹ c + N` with `N` an integer vector.

  The chain is: `projP_mem_span` gives any point of the plane its coordinates, `checkDir_sound`
  covers those coordinates, `site_eq` says what the covering site is, and `line_meets_ball_iff`
  converts the resulting distance bound back into an intersecting line.

  Three small facts do the work.  `det3` is invariant under cyclic permutation, so the checker's
  `det3 c v p` is the Cramer numerator `det3 p c v`.  The sign `s = det (p,u,v) = ±1` satisfies
  `1/s = s`, which is why the checker can multiply where Cramer divides.  And `modD` changes a
  coordinate by a multiple of `D`, i.e.\ by an integer number of lattice steps, which the
  existentially quantified translate index absorbs.
-/

import Horizon.Span
import Mathlib.Tactic.Module

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-! ### Integer vector arithmetic, enough to name a lattice translate -/

def V3.add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def V3.zsmul (n : Int) (a : V3) : V3 := ⟨n * a.x, n * a.y, n * a.z⟩

@[simp] lemma toE_add (a b : V3) : (V3.add a b).toE = a.toE + b.toE := by
  ext i; fin_cases i <;> simp [V3.add, V3.toE]

@[simp] lemma toE_zsmul (n : Int) (a : V3) : (V3.zsmul n a).toE = (n : ℝ) • a.toE := by
  ext i; fin_cases i <;> simp [V3.zsmul, V3.toE]

/-! ### The three small facts -/

lemma det3_cyc (a b c : V3) : det3 a b c = det3 c a b := by
  simp only [det3]; ring

lemma dete_smul_mid (p z v : E) (t : ℝ) : dete p (t • z) v = t * dete p z v := by
  simp only [dete, PiLp.smul_apply, smul_eq_mul]; ring

lemma dete_smul_last (p u z : E) (t : ℝ) : dete p u (t • z) = t * dete p u z := by
  simp only [dete, PiLp.smul_apply, smul_eq_mul]; ring

/-- `modD a D` differs from `a` by a multiple of `D`. -/
lemma modD_sub_dvd (a D : Int) : ∃ m : Int, modD a D = a - D * m := by
  have h2 : (a - modD a D) % D = 0 := by
    simp [modD, Int.sub_emod, Int.add_emod_right, Int.emod_emod_of_dvd]
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h2
  exact ⟨m, by omega⟩

/-! ### Step 4: a site is the projection of a real centre -/

lemma site_eq (p u v c : V3) (D : Int) (hD : 0 < D)
    (hs : det3 p u v = 1 ∨ det3 p u v = -1)
    (hp : ⟪p.toE, p.toE⟫ ≠ 0) (j k : Int) :
    ∃ N : V3,
      site p u v D (siteCoords (det3 p u v) p u v c) j k
        = projP p.toE (((D : ℝ))⁻¹ • c.toE + N.toE) := by
  have hD0 : ((D : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hD)
  have hsne : ((det3 p u v : Int) : ℝ) ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hdete : dete p.toE u.toE v.toE = ((det3 p u v : Int) : ℝ) := dete_toE p u v
  have hdne : dete p.toE u.toE v.toE ≠ 0 := by rw [hdete]; exact hsne
  obtain ⟨m1, hm1⟩ := modD_sub_dvd (siteCoords (det3 p u v) p u v c).1 D
  obtain ⟨m2, hm2⟩ := modD_sub_dvd (siteCoords (det3 p u v) p u v c).2 D
  -- the translate: `modD` moved each coordinate by `m` lattice steps, so put them back
  refine ⟨V3.add (V3.zsmul (j - m1) u) (V3.zsmul (k - m2) v), ?_⟩
  rw [projP_add, projP_mem_span hdne hp, toE_add, toE_zsmul, toE_zsmul,
    projP_add, projP_smul, projP_smul]
  simp only [site, pt, pt', dete_smul_mid, dete_smul_last, dete_toE]
  rw [hm1, hm2]
  simp only [siteCoords, det3_cyc c v p, det3_cyc u c p]
  -- both sides are combinations of `π_p u` and `π_p v`; compare coefficients.  The only
  -- non-formal step is `1/s = s`, supplied by splitting on the sign.
  match_scalars <;>
    (rcases hs with h | h <;> rw [h] <;> push_cast <;> field_simp <;> ring)

/-! ### Step 5: from the checker's Bool to lines in R^3 -/

/-- `checkDir` returns `true` only after verifying `det (p,u,v) = ±1`, so a passing certificate
carries its own unimodularity witness. -/
lemma det3_of_checkDir {D : Int} {balls : List Ball} {d : Dir}
    (h : checkDir D balls d = true) :
    det3 d.p d.u d.v = 1 ∨ det3 d.p d.u d.v = -1 := by
  rw [checkDir] at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    omega

/-- And hence `p ≠ 0`, which is what the projection along `p` needs. -/
lemma dot_self_pos {p u v : V3} (hs : det3 p u v = 1 ∨ det3 p u v = -1) : 0 < dot p p := by
  have h0 : 0 ≤ dot p p := by
    simp only [dot]
    nlinarith [mul_self_nonneg p.x, mul_self_nonneg p.y, mul_self_nonneg p.z]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have hx : p.x = 0 := by
      simp only [dot] at h
      nlinarith [mul_self_nonneg p.x, mul_self_nonneg p.y, mul_self_nonneg p.z]
    have hy : p.y = 0 := by
      simp only [dot] at h
      nlinarith [mul_self_nonneg p.x, mul_self_nonneg p.y, mul_self_nonneg p.z]
    have hz : p.z = 0 := by
      simp only [dot] at h
      nlinarith [mul_self_nonneg p.x, mul_self_nonneg p.y, mul_self_nonneg p.z]
    rcases hs with hs | hs <;> · simp only [det3, hx, hy, hz] at hs; omega

/-- **The scatterer family.**  Ball `i` of the certificate sits at `D⁻¹ cᵢ` with radius
`rnᵢ/rdᵢ`, and every `ℤ³`-translate of it is a scatterer.  A `Set`, not a `List`: the family is
infinite, which is exactly what the statement about lines in `ℝ³` needs. -/
def Config (D : Int) (balls : List Ball) : Set (E × ℝ) :=
  {b | ∃ bl ∈ balls, ∃ N : V3, b = ((D : ℝ)⁻¹ • bl.c.toE + N.toE, (bl.rn : ℝ) / bl.rd)}

/-- **LAYER 3.**  If the certificate for a direction passes the kernel check, then *every* line
of that direction in `ℝ³` meets a ball of the configuration -- with the ball, the integer
translate and the parameter along the line all produced explicitly. -/
theorem line_blocked {D : Int} (hD : 0 < D) {balls : List Ball}
    (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) {d : Dir}
    (h : checkDir D balls d = true) (q : E) :
    ∃ bl ∈ balls, ∃ (N : V3) (t : ℝ),
      dist (q + t • d.p.toE) ((D : ℝ)⁻¹ • bl.c.toE + N.toE) < (bl.rn : ℝ) / bl.rd := by
  have hs := det3_of_checkDir h
  have hpp : 0 < dot d.p d.p := dot_self_pos hs
  have hp : ⟪d.p.toE, d.p.toE⟫ ≠ 0 := by rw [inner_toE]; exact_mod_cast hpp.ne'
  have hdne : dete d.p.toE d.u.toE d.v.toE ≠ 0 := by
    rw [dete_toE]; rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
  -- the coordinates of `π_p q` in the certificate's basis, by Cramer
  set x := dete d.p.toE q d.v.toE / dete d.p.toE d.u.toE d.v.toE with hxdef
  set y := dete d.p.toE d.u.toE q / dete d.p.toE d.u.toE d.v.toE with hydef
  have hq : projP d.p.toE q = pt d.p d.u d.v x y := by
    rw [projP_mem_span hdne hp q, pt'_toE]
  -- layer 2 covers those coordinates
  obtain ⟨i, bl, sc, j, k, h1, h2, h3⟩ := checkDir_sound hD balls hpos d hpp h x y
  have hmem : bl ∈ balls := List.mem_of_getElem? h1
  have hsc : sc = siteCoords (det3 d.p d.u d.v) d.p d.u d.v bl.c := by
    rw [List.getElem?_map, h1, Option.map_some] at h2
    exact (Option.some_inj.mp h2).symm
  -- and the covering site is a real centre plus a real lattice vector
  obtain ⟨N, hN⟩ := site_eq d.p d.u d.v bl.c D hD hs hp j k
  refine ⟨bl, hmem, N, (line_meets_ball_iff hp q _ _).2 ?_⟩
  rw [projP_sub, hq, ← hN, ← hsc]
  exact h3

/-- The same fact as the non-existence of a free line. -/
theorem no_free_line_of_checkDir {D : Int} (hD : 0 < D) {balls : List Ball}
    (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) {d : Dir}
    (h : checkDir D balls d = true) (q : E) :
    ¬ FreeLine (Config D balls) q d.p.toE := by
  intro hfree
  obtain ⟨bl, hmem, N, t, ht⟩ := line_blocked hD hpos h q
  exact hfree _ ⟨bl, hmem, N, rfl⟩ t ht

/-- Over a whole list of directions at once. -/
theorem no_free_line_of_checkAll {D : Int} (hD : 0 < D) {balls : List Ball}
    (hpos : ∀ bl ∈ balls, 0 < bl.rn ∧ 0 < bl.rd) {ds : List Dir}
    (h : checkAll D balls ds = true) {d : Dir} (hd : d ∈ ds) (q : E) :
    ¬ FreeLine (Config D balls) q d.p.toE := by
  simp only [checkAll] at h
  exact no_free_line_of_checkDir hD hpos (List.all_eq_true.mp h d hd) q

end

end Horizon
