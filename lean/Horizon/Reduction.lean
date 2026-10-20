/-
  From the certified directions to EVERY line of R^3 (the case split of Section 4.5 of the paper).

  `Blocked.lean` proves that no line of a *certified* direction is free.  Finite horizon
  claims more: no line at all.  Bridging the two is the case split plus the bound of `Hermite.lean`, and
  in d = 3 it is a trichotomy on the lattice hull V(v) -- the smallest subspace spanned by lattice
  vectors that contains v.

    dim V(v) = 3   v is totally irrational.  Then Z^3 + R v is DENSE, so a line of direction v
                   passes within any epsilon of a translate of any single centre, and one ball
                   blocks it.  This is exactly `Kronecker.dense_lineGroup`, and it is proved
                   below -- no certificate is consulted at all.

    dim V(v) = 2   v is irrational inside a rational plane n-perp.  The condition collapses to
                   the gap condition G_n < 2r on the line R n, and G_n <= 1/|n| makes all but
                   finitely many n automatic.  Needs Kronecker in Lambda-coordinates plus the
                   splitting of the closure of pi_v(C_i).

    dim V(v) = 1   v is rational.  This is the certificate's case, and completeness of the index
                   set is the bound of `Hermite.lean`.

  In d = 3, dim V(v) = 3 iff NO nonzero integer vector is orthogonal to v: a proper lattice
  subspace containing v is either a rational plane n-perp (giving n orthogonal to v) or a rational
  line (and then v is rational, which also supplies such an n).  So the trichotomy below is a
  genuine case split on an explicit arithmetic condition, not on the hull.
-/

import Horizon.Blocked
import Horizon.Kronecker
import Horizon.Hermite

namespace Horizon

noncomputable section
open Kronecker Submodule Module
open scoped RealInnerProductSpace

/-! ### The configuration as a parameter

Everything below that is not the quadtree certificate needs exactly four balls of the
configuration: the FCC family.  Carrying the ball list as a parameter, with `FccIn` and a
certificate hypothesis, is what lets a second configuration reuse the whole development. -/

/-- The four FCC balls of radius `707/2000` belong to the list `B`. -/
def FccIn (B : List Ball) : Prop :=
  (⟨⟨0, 0, 0⟩, 707, 2000⟩ : Ball) ∈ B ∧ (⟨⟨6, 6, 0⟩, 707, 2000⟩ : Ball) ∈ B ∧
  (⟨⟨6, 0, 6⟩, 707, 2000⟩ : Ball) ∈ B ∧ (⟨⟨0, 6, 6⟩, 707, 2000⟩ : Ball) ∈ B

/-- `B` blocks every direction of the index set: this is what a quadtree certificate for `B`
delivers, and the only thing the rational case takes from one. -/
def MeetsDirs (B : List Ball) : Prop :=
  ∀ d ∈ dirs, ∀ q : E, ∃ bl ∈ B, ∃ (N : V3) (t : ℝ),
    dist (q + t • d.p.toE) ((D : ℝ)⁻¹ • bl.c.toE + N.toE) < (bl.rn : ℝ) / bl.rd

/-- An integer vector, from its coordinates. -/
def V3.ofFin (m : Fin 3 → Int) : V3 := ⟨m 0, m 1, m 2⟩

@[simp] lemma ofFin_toE (m : Fin 3 → Int) (i : Fin 3) :
    (V3.ofFin m).toE i = (m i : ℝ) := by
  fin_cases i <;> simp [V3.ofFin, V3.toE]

/-! ### dim V(v) = 3 : the totally irrational directions -/

/-- **Case `dim V(v) = 3`.**  If no nonzero integer vector is orthogonal to `v`, then *one* ball
of positive radius blocks every line of direction `v` -- the certificate is not used.

The reason is density: `ℤ³ + ℝv` is dense by `Kronecker.dense_lineGroup`, so some lattice
translate of the line passes within `r` of the centre. -/
theorem line_meets_of_irrational {D : Int} (hD : 0 < D) {balls : List Ball}
    {bl : Ball} (hbl : bl ∈ balls) (hr : 0 < (bl.rn : ℝ) / bl.rd)
    {v : E} (hirr : ∀ m : Fin 3 → Int, (∑ i, (m i : ℝ) * v i) = 0 → m = 0) (q : E) :
    ∃ b ∈ Config D balls, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  set z : E := (D : ℝ)⁻¹ • bl.c.toE with hz
  set r : ℝ := (bl.rn : ℝ) / bl.rd with hrdef
  -- the line group is dense, so it meets the ball of radius `r` about `q - z`
  have hdense := Kronecker.dense_lineGroup v hirr
  obtain ⟨w, hwball, hwmem⟩ :=
    (Metric.dense_iff.1 hdense) (q - z) r hr
  obtain ⟨m, t, hmt⟩ := hwmem
  -- `w = N + t • v` with `N` an integer vector
  set N : V3 := V3.ofFin m with hN
  have hw : w = N.toE + t • v := by
    ext i
    simpa [hN] using hmt i
  refine ⟨(z + N.toE, r), ⟨bl, hbl, N, by simp [hz, hrdef]⟩, -t, ?_⟩
  have : q + (-t) • v - (z + N.toE) = (q - z) - w := by
    rw [hw]; module
  rw [dist_eq_norm, this, ← dist_eq_norm]
  simpa [dist_comm] using hwball

/-! ### dim V(v) = 2 : the structure of the hull

The case split rests on the closure of `π_v(Cᵢ)` splitting along the lattice hull `V(v)`.  Its structural
half -- identifying `V(v)` -- is proved here: for `v` irrational and orthogonal to a nonzero
integer vector `n`, the maximal subspace of the hull is exactly the rational plane `n^⊥`. -/

/-- The three standard basis vectors, as integer vectors. -/
def stdV3 : Fin 3 → V3 := ![⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩]

lemma sum_smul_stdV3 (a : Fin 3 → Int) :
    ∑ i, (a i) • (stdV3 i).toE = (V3.ofFin a).toE := by
  ext j
  fin_cases j <;>
    simp [stdV3, V3.ofFin, V3.toE, Fin.sum_univ_three] <;> push_cast <;> ring

/-- `projP v x = 0` exactly when `x` is a multiple of `v`. -/
lemma projP_eq_zero_iff {v x : E} (hv : ⟪v, v⟫ ≠ 0) :
    projP v x = 0 ↔ ∃ c : ℝ, x = c • v := by
  constructor
  · intro h
    exact ⟨⟪x, v⟫ / ⟪v, v⟫, by rw [← sub_eq_zero]; simpa [projP] using h⟩
  · rintro ⟨c, rfl⟩
    rw [projP_smul, projP_self hv, smul_zero]

lemma projP_zsmul (v : E) (m : ℤ) (x : E) : projP v (m • x) = m • projP v x := by
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, projP_smul]

lemma projP_sum {ι : Type*} (s : Finset ι) (v : E) (g : ι → E) :
    projP v (∑ i ∈ s, g i) = ∑ i ∈ s, projP v (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [projP]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, projP_add, ih]

lemma inner_projP_left (v x : E) : ⟪v, projP v x⟫ = 0 := by
  by_cases h : ⟪v, v⟫ = 0
  · have hv0 : v = 0 := inner_self_eq_zero.1 h
    simp [hv0]
  · have hexp : ⟪v, projP v x⟫ = ⟪v, x⟫ - (⟪x, v⟫ / ⟪v, v⟫) * ⟪v, v⟫ := by
      simp [projP, inner_sub_right, real_inner_smul_right]
    rw [hexp, div_mul_cancel₀ _ h, real_inner_comm x v, sub_self]

/-- The closure of `ℤ³ + ℝv`. -/
def hull (v : E) : AddSubgroup E := (lineGroup v).topologicalClosure

lemma toE_mem_lineGroup (v : E) (x : V3) : x.toE ∈ lineGroup v :=
  ⟨![x.x, x.y, x.z], 0, fun i => by fin_cases i <;> simp [V3.toE]⟩

lemma toE_eq_zero {x : V3} (h : x.toE = 0) : x = ⟨0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := x
  have h0 : ∀ i : Fin 3, (V3.toE ⟨a, b, c⟩) i = 0 := fun i => by rw [h]; simp
  have h1 := h0 0; have h2 := h0 1; have h3 := h0 2
  simp [V3.toE] at h1 h2 h3
  simp [h1, h2, h3]

lemma mem_hull {v x : E} (hx : x ∈ lineGroup v) : x ∈ hull v :=
  (lineGroup v).le_topologicalClosure hx

lemma isClosed_hull (v : E) : IsClosed (hull v : Set E) :=
  (lineGroup v).isClosed_topologicalClosure

/-- **Case 2, the density core.**  If `v ≠ 0` is not a real multiple of an integer vector, the
closure of `ℤ³ + ℝv` contains a subspace of dimension at least 2.

Suppose not.  Then the maximal subspace is exactly `ℝv`, so every integer vector splits as
(multiple of `v`) + (transverse part), and its `π_v`-projection *is* that transverse part.  So the
three standard basis vectors project into a discrete subgroup of the plane `v^⊥`, injectively --
injectively because `v` is irrational -- and `ℤ³` has rank 3.  `not_mem_of_rank_lt` forbids it. -/
theorem two_le_finrank_lineSpan_hull {v : E} (hv : v ≠ 0)
    (hirr : ¬ ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE) :
    2 ≤ Module.finrank ℝ (lineSpan (hull v)) := by
  by_contra hlt
  push Not at hlt
  have hvv : ⟪v, v⟫ ≠ 0 := fun h => hv (inner_self_eq_zero.1 h)
  have hvV : v ∈ lineSpan (hull v) := fun t => mem_hull (smul_mem_lineGroup v t)
  have hspan_le : (Submodule.span ℝ {v}) ≤ lineSpan (hull v) :=
    (Submodule.span_singleton_le_iff_mem v _).2 hvV
  have hdim1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
    finrank_span_singleton hv
  have hV : lineSpan (hull v) = Submodule.span ℝ {v} :=
    (Submodule.eq_of_le_of_finrank_le hspan_le (by omega)).symm
  set K := transverse (hull v) with hK
  -- every integer vector projects into the transverse part
  have hproj : ∀ x : V3, projP v x.toE ∈ K := by
    intro x
    obtain ⟨w, hw, k, hk, hx⟩ := mem_add (mem_hull (toE_mem_lineGroup v x))
    have hw0 : projP v w = 0 := by
      rw [hV] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [projP_smul, projP_self hvv, smul_zero]
    have hkperp : ⟪k, v⟫ = 0 := by
      have hmem : k ∈ (lineSpan (hull v))ᗮ := hk.2
      rw [hV] at hmem
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hmem v (Submodule.mem_span_singleton_self v)
    have hkk : projP v k = k := by simp [projP, hkperp]
    rw [hx, projP_add, hw0, hkk, zero_add]
    exact hk
  set f : Fin 3 → E := fun i => projP v (stdV3 i).toE with hf
  have hfK : ∀ i, f i ∈ K := fun i => hproj (stdV3 i)
  -- independence, because `v` is irrational
  have hindep : LinearIndependent ℤ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum : projP v ((V3.ofFin a).toE) = 0 := by
      rw [← sum_smul_stdV3, projP_sum]
      simpa [hf, projP_zsmul] using ha
    obtain ⟨c, hc⟩ := (projP_eq_zero_iff hvv).1 hsum
    have ha0 : V3.ofFin a = ⟨0, 0, 0⟩ := by
      by_contra hne
      have hcne : c ≠ 0 := by
        rintro rfl
        exact hne (toE_eq_zero (by simpa using hc))
      exact hirr ⟨V3.ofFin a, c⁻¹, hne, by rw [hc, smul_smul, inv_mul_cancel₀ hcne, one_smul]⟩
    have h3 : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
      simpa [V3.ofFin, V3.mk.injEq] using ha0
    intro i
    fin_cases i
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2
  -- discreteness, from the gap on the transverse part
  obtain ⟨ε, hε, hgap⟩ := exists_gap (hull v) (isClosed_hull v)
  have hsub : Submodule.span ℤ (Set.range f) ≤ AddSubgroup.toIntSubmodule K := by
    rw [Submodule.span_le]; rintro x ⟨i, rfl⟩; exact hfK i
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range f)) :=
    discreteTopology_of_gap hε (fun x hx => hgap x (hsub hx))
  -- and they all lie in the plane `v^⊥`, of dimension 2
  refine Kronecker.not_mem_of_rank_lt f hindep (F := (Submodule.span ℝ ({v} : Set E))ᗮ) (fun i => ?_) hdisc ?_
  · exact (Submodule.mem_orthogonal _ _).2 (fun u hu => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [real_inner_smul_left, hf]
      simp [inner_projP_left])
  · have := Submodule.finrank_add_finrank_orthogonal (K := (Submodule.span ℝ ({v} : Set E)))
    rw [hdim1] at this
    have h3 : Module.finrank ℝ E = 3 := by simp [E]
    omega


/-- The closed subgroup on which `⟪n, ·⟫` is an integer.  `ℤ³ + ℝv` sits inside it whenever
`n ⊥ v`, which is what confines the hull to the plane `n^⊥`. -/
def intPairing (n : E) : AddSubgroup E where
  carrier := {x | ∃ k : ℤ, ⟪n, x⟫ = (k : ℝ)}
  add_mem' := by
    rintro x y ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨j + k, by rw [inner_add_right, hj, hk]; push_cast; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨-k, by rw [inner_neg_right, hk]; push_cast; ring⟩

lemma isClosed_intPairing (n : E) : IsClosed (intPairing n : Set E) := by
  have : (intPairing n : Set E) = (fun x => ⟪n, x⟫) ⁻¹' (Set.range ((↑) : ℤ → ℝ)) := by
    ext x; simp [intPairing, eq_comm]
  rw [this]
  exact Real.isClosed_range_intCast.preimage (continuous_const.inner continuous_id)

/-- **The case split, structural half.**  For `v` irrational and orthogonal to a nonzero integer
vector `n`, the maximal subspace of the hull is exactly the rational plane `n^⊥`.

Two inclusions.  `⊆`: `ℤ³ + ℝv` lies in `intPairing n`, which is closed, so the hull does too;
a *subspace* on which `⟪n,·⟫` is always an integer is annihilated by `n`.  `⊇`: by dimension,
from `two_le_finrank_lineSpan_hull`. -/
theorem lineSpan_hull_eq {v : E} (hv : v ≠ 0)
    (hirr : ¬ ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE)
    {n : V3} (hn : n.toE ≠ 0) (hperp : ⟪n.toE, v⟫ = 0) :
    lineSpan (hull v) = (Submodule.span ℝ ({n.toE} : Set E))ᗮ := by
  -- the hull lies in the integer-pairing subgroup
  have hle : hull v ≤ intPairing n.toE := by
    refine AddSubgroup.topologicalClosure_minimal _ ?_ (isClosed_intPairing _)
    rintro x ⟨m, t, hx⟩
    refine ⟨dot n (V3.ofFin m), ?_⟩
    have : x = (V3.ofFin m).toE + t • v := by ext i; simpa using hx i
    rw [this, inner_add_right, real_inner_smul_right, hperp, mul_zero, add_zero, inner_toE]
  -- hence the maximal subspace is annihilated by `n`
  have hsub : lineSpan (hull v) ≤ (Submodule.span ℝ ({n.toE} : Set E))ᗮ := by
    intro u hu
    have hz : ⟪n.toE, u⟫ = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := hle (hu ((2 * ⟪n.toE, u⟫)⁻¹))
      rw [real_inner_smul_right] at hk
      have h2 : (2 * ⟪n.toE, u⟫)⁻¹ * ⟪n.toE, u⟫ = 1 / 2 := by field_simp
      rw [h2] at hk
      have h2k : (2 * k : ℤ) = 1 := by
        have : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith [hk]
        exact_mod_cast this
      omega
    exact (Submodule.mem_orthogonal _ _).2 (fun w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [real_inner_smul_left, hz, mul_zero])
  -- and by dimension the inclusion is an equality
  have hdimperp : Module.finrank ℝ ((Submodule.span ℝ ({n.toE} : Set E))ᗮ) = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (K := Submodule.span ℝ ({n.toE} : Set E))
    rw [finrank_span_singleton hn] at h1
    have h3 : Module.finrank ℝ E = 3 := by simp
    omega
  exact Submodule.eq_of_le_of_finrank_le hsub
    (by rw [hdimperp]; exact two_le_finrank_lineSpan_hull hv hirr)


/-- `π_v` does not change the pairing with anything orthogonal to `v`. -/
lemma inner_projP_right {v n x : E} (hperp : ⟪n, v⟫ = 0) : ⟪projP v x, n⟫ = ⟪x, n⟫ := by
  have h' : ⟪v, n⟫ = 0 := by rw [real_inner_comm]; exact hperp
  simp [projP, inner_sub_left, real_inner_smul_left, h']

/-- **The approximation property of the maximal subspace.**  Every point of `lineSpan (hull v)`
orthogonal to `v` is `π_v`-approximated, to any accuracy, by an integer vector.

This is where `V ⊆ hull v` does its work, and it replaces the density of `π_v(Λ)` that a
proof on paper gets from Kronecker in `Λ`-coordinates. -/
lemma exists_approx {v : E} (hvv : ⟪v, v⟫ ≠ 0) {w : E} (hw : w ∈ lineSpan (hull v))
    (hwv : ⟪w, v⟫ = 0) {ε : ℝ} (hε : 0 < ε) : ∃ N : V3, ‖w - projP v N.toE‖ < ε := by
  have hwH : w ∈ hull v := lineSpan_le _ hw
  have hwcl : w ∈ closure ((lineGroup v : AddSubgroup E) : Set E) := by
    rw [← AddSubgroup.topologicalClosure_coe]; exact hwH
  obtain ⟨h, hh, hlt⟩ := Metric.mem_closure_iff.1 hwcl ε hε
  obtain ⟨m, t, hm⟩ := hh
  refine ⟨V3.ofFin m, ?_⟩
  have hheq : h = (V3.ofFin m).toE + t • v := by ext i; simpa using hm i
  have hpw : projP v w = w := by simp [projP, hwv]
  have hph : projP v h = projP v (V3.ofFin m).toE := by
    rw [hheq, projP_add, projP_smul, projP_self hvv, smul_zero, add_zero]
  calc ‖w - projP v (V3.ofFin m).toE‖
      = ‖projP v (w - h)‖ := by rw [projP_sub, hpw, hph]
    _ ≤ ‖w - h‖ := norm_projP_le hvv _
    _ < ε := by rwa [dist_eq_norm] at hlt


/-- **Case `dim V(v) = 2`, given the one-dimensional covering.**

The whole two-dimensional problem collapses to intervals on the line `ℝn`: split
`π_v(q - z)` into its `n`-component `c • n` and a remainder `w` orthogonal to `n`.  The
one-dimensional hypothesis bounds `‖c • n‖`; `w` lies in the maximal subspace, so `exists_approx`
puts an integer vector within any `ε` of it in projection.  The triangle inequality finishes --
no orthogonal decomposition of `v^⊥` is needed. -/
theorem line_meets_of_planar_of_cover {B : List Ball} {v : E} (hv : v ≠ 0)
    (hirr : ¬ ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE)
    {n : V3} (hn : n.toE ≠ 0) (hperp : ⟪n.toE, v⟫ = 0)
    (hcov : ∀ s : ℝ, ∃ bl ∈ B, ∃ N₀ : V3,
        |s - ⟪(D : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((bl.rn : ℝ) / bl.rd) * ‖n.toE‖)
    (q : E) :
    ∃ b ∈ Config D B, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  have hvv : ⟪v, v⟫ ≠ 0 := fun h => hv (inner_self_eq_zero.1 h)
  have hV := lineSpan_hull_eq hv hirr hn hperp
  obtain ⟨bl, hbl, N₀, hN₀⟩ := hcov ⟪q, n.toE⟫
  set z : E := (D : ℝ)⁻¹ • bl.c.toE + N₀.toE with hz
  set r : ℝ := (bl.rn : ℝ) / bl.rd with hr
  set nn : ℝ := ‖n.toE‖ with hnn
  have hnn0 : 0 < nn := norm_pos_iff.2 hn
  have hnn2 : ⟪n.toE, n.toE⟫ = nn ^ 2 := real_inner_self_eq_norm_sq _
  set c : ℝ := ⟪q - z, n.toE⟫ / nn ^ 2 with hc
  -- the `n`-component is short, by hypothesis
  have hcb : |c| * nn < r := by
    have h1 : |⟪q - z, n.toE⟫| < r * nn := by rw [inner_sub_left]; exact hN₀
    have h2 : |c| * nn = |⟪q - z, n.toE⟫| / nn := by
      rw [hc, abs_div, abs_of_pos (by positivity : (0:ℝ) < nn ^ 2)]
      field_simp
    rw [h2, div_lt_iff₀ hnn0]
    linarith
  -- the remainder lies in the maximal subspace
  set w : E := projP v (q - z) - c • n.toE with hw
  have hwn : ⟪n.toE, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, hnn2,
      real_inner_comm (projP v (q - z)) n.toE, inner_projP_right hperp, hc]
    field_simp
    ring
  have hwv : ⟪w, v⟫ = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero, real_inner_comm]
    exact inner_projP_left v (q - z)
  have hwV : w ∈ lineSpan (hull v) := by
    rw [hV]
    exact (Submodule.mem_orthogonal _ _).2 (fun u hu => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [real_inner_smul_left, hwn, mul_zero])
  obtain ⟨N₁, hN₁⟩ := exists_approx hvv hwV hwv (show (0:ℝ) < r - |c| * nn by linarith)
  refine ⟨(z + N₁.toE, r), ⟨bl, hbl, V3.add N₀ N₁, by
      simp only [hz, toE_add, Prod.mk.injEq]
      exact ⟨by abel, rfl⟩⟩,
    (line_meets_ball_iff hvv q (z + N₁.toE) r).2 ?_⟩
  have hsplit : projP v (q - (z + N₁.toE)) = (w - projP v N₁.toE) + c • n.toE := by
    rw [hw, show q - (z + N₁.toE) = (q - z) - N₁.toE from by abel, projP_sub]
    abel
  have hcn : ‖c • n.toE‖ = |c| * nn := by rw [norm_smul, Real.norm_eq_abs]
  calc ‖projP v (q - (z + N₁.toE))‖
      = ‖(w - projP v N₁.toE) + c • n.toE‖ := by rw [hsplit]
    _ ≤ ‖w - projP v N₁.toE‖ + ‖c • n.toE‖ := norm_add_le _ _
    _ < r := by rw [hcn]; linarith


/-! ### The goal, and what is left

The trichotomy is on an explicit arithmetic condition, so the assembly is a plain case split. -/

/-- **Bezout in three variables.**  The pairings `⟪N, n⟫` for `N` an integer vector realise
`gcd n` -- hence, by scaling, every multiple of it.  For primitive `n` that is every integer,
which is what puts the projected centres at every integer height along `n`. -/
lemma exists_dot_eq_gcd (n : V3) :
    ∃ e : V3, dot e n = (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) := by
  have h1 := Int.gcd_eq_gcd_ab n.x n.y
  have h2 := Int.gcd_eq_gcd_ab ((Int.gcd n.x n.y : ℕ) : ℤ) n.z
  refine ⟨⟨Int.gcdA n.x n.y * Int.gcdA ((Int.gcd n.x n.y : ℕ) : ℤ) n.z,
           Int.gcdB n.x n.y * Int.gcdA ((Int.gcd n.x n.y : ℕ) : ℤ) n.z,
           Int.gcdB ((Int.gcd n.x n.y : ℕ) : ℤ) n.z⟩, ?_⟩
  simp only [dot]
  rw [h2, h1]
  ring

/-- For a primitive `n`, every integer is a pairing. -/
lemma exists_dot_eq (n : V3) (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1) (k : ℤ) :
    ∃ N : V3, dot N n = k := by
  obtain ⟨e, he⟩ := exists_dot_eq_gcd n
  exact ⟨⟨k * e.x, k * e.y, k * e.z⟩, by
    simp only [dot] at he ⊢
    rw [show k * e.x * n.x + k * e.y * n.y + k * e.z * n.z
        = k * (e.x * n.x + e.y * n.y + e.z * n.z) from by ring, he, hprim, mul_one]⟩


/-- The pairing of a configuration centre with `n`, in closed form. -/
lemma inner_centre (bl : Ball) (N₀ n : V3) :
    ⟪(D : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫ = (dot bl.c n : ℝ) / D + (dot N₀ n : ℝ) := by
  rw [inner_add_left, real_inner_smul_left, inner_toE, inner_toE]
  ring

/-- Divide an integer vector by the gcd of its coordinates: every nonzero `n` is a positive
multiple of a primitive one. -/
lemma exists_primitive (n : V3) (hn : n ≠ ⟨0, 0, 0⟩) :
    ∃ (n' : V3) (g : ℤ), 0 < g ∧ n.x = g * n'.x ∧ n.y = g * n'.y ∧ n.z = g * n'.z ∧
      (Int.gcd (Int.gcd n'.x n'.y : ℤ) n'.z : ℤ) = 1 := by
  obtain ⟨x, y, z⟩ := n
  simp only at *
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = ((Int.gcd (Int.gcd x y : ℤ) z : ℕ) : ℤ) := ⟨_, rfl⟩
  have hgx : g ∣ x := by
    rw [hgdef]; exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
  have hgy : g ∣ y := by
    rw [hgdef]; exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have hgz : g ∣ z := by rw [hgdef]; exact Int.gcd_dvd_right _ _
  have hgnn : (0:ℤ) ≤ g := by rw [hgdef]; exact Int.natCast_nonneg _
  have hgpos : 0 < g := by
    rcases hgnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : g = 0 := h.symm
      rw [hz] at hgx hgy hgz
      exact hn (by rw [zero_dvd_iff.1 hgx, zero_dvd_iff.1 hgy, zero_dvd_iff.1 hgz])
  obtain ⟨a, ha⟩ := hgx; obtain ⟨b, hb⟩ := hgy; obtain ⟨c, hc⟩ := hgz
  refine ⟨⟨a, b, c⟩, g, hgpos, ha, hb, hc, ?_⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℤ, d = ((Int.gcd (Int.gcd a b : ℤ) c : ℕ) : ℤ) := ⟨_, rfl⟩
  have hda : d ∣ a := by
    rw [hddef]; exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
  have hdb : d ∣ b := by
    rw [hddef]; exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have hdc : d ∣ c := by rw [hddef]; exact Int.gcd_dvd_right _ _
  have h1 : g * d ∣ x := by rw [ha]; exact mul_dvd_mul_left g hda
  have h2 : g * d ∣ y := by rw [hb]; exact mul_dvd_mul_left g hdb
  have h3 : g * d ∣ z := by rw [hc]; exact mul_dvd_mul_left g hdc
  -- `g*d` divides every coordinate, hence divides the Bezout combination that equals `g`
  obtain ⟨e, he⟩ := exists_dot_eq_gcd ⟨x, y, z⟩
  have hgd : g * d ∣ g := by
    conv_rhs => rw [hgdef, ← he]
    simp only [dot]
    exact dvd_add (dvd_add (h1.mul_left _) (h2.mul_left _)) (h3.mul_left _)
  obtain ⟨k, hk⟩ := hgd
  have hdk : d * k = 1 := mul_left_cancel₀ hgpos.ne' (by rw [mul_one, ← mul_assoc]; exact hk.symm)
  rw [← hddef]
  exact Int.eq_one_of_dvd_one (by rw [hddef]; exact Int.natCast_nonneg _) ⟨k, hdk.symm⟩


lemma one_le_sq {a : ℤ} (ha : a ≠ 0) : 1 ≤ a * a := by
  have h : 1 ≤ a ∨ a ≤ -1 := by omega
  rcases h with h | h <;> nlinarith

lemma one_le_dot_self {n : V3} (hn : n ≠ ⟨0, 0, 0⟩) : 1 ≤ dot n n := by
  obtain ⟨x, y, z⟩ := n
  simp only [dot] at *
  have hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨rfl, rfl, rfl⟩; exact hn rfl
  rcases (by tauto : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) with h | h | h
  · nlinarith [one_le_sq h, mul_self_nonneg y, mul_self_nonneg z]
  · nlinarith [one_le_sq h, mul_self_nonneg x, mul_self_nonneg z]
  · nlinarith [one_le_sq h, mul_self_nonneg x, mul_self_nonneg y]

/-- The two numeric facts about `ρ = 707/2000` that the covering needs. -/
lemma quarter_lt {n : V3} (hn : 1 ≤ dot n n) : (1:ℝ)/4 < (707/2000) * ‖n.toE‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, norm_toE_sq]
  have h1 : (1:ℝ) ≤ (dot n n : ℝ) := by exact_mod_cast hn
  nlinarith

lemma half_lt {n : V3} (hn : 3 ≤ dot n n) : (1:ℝ)/2 < (707/2000) * ‖n.toE‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, norm_toE_sq]
  have h1 : (3:ℝ) ≤ (dot n n : ℝ) := by exact_mod_cast hn
  nlinarith


/-- **The one-dimensional covering, for primitive `n`.** -/
theorem cover_line_prim {B : List Ball} (hB : FccIn B) (n : V3) (hn : n ≠ ⟨0, 0, 0⟩)
    (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1) (s : ℝ) :
    ∃ bl ∈ B, ∃ N₀ : V3,
      |s - ((dot bl.c n : ℝ) / D + (dot N₀ n : ℝ))| < ((bl.rn : ℝ) / bl.rd) * ‖n.toE‖ := by
  have hN1 : 1 ≤ dot n n := one_le_dot_self hn
  by_cases hbig : 3 ≤ dot n n
  · -- heights are all of ℤ; round to the nearest
    obtain ⟨N₀, hN₀⟩ := exists_dot_eq n hprim (round s)
    refine ⟨⟨⟨0, 0, 0⟩, 707, 2000⟩, hB.1, N₀, ?_⟩
    have hd0 : dot (⟨0, 0, 0⟩ : V3) n = 0 := by simp [dot]
    rw [hd0, hN₀]
    have h1 : |s - (((0 : ℤ) : ℝ) / D + ((round s : ℤ) : ℝ))| = |s - round s| := by
      norm_num
    rw [h1]
    calc |s - (round s : ℝ)| ≤ 1/2 := abs_sub_round s
      _ < (707/2000 : ℝ) * ‖n.toE‖ := half_lt hbig
      _ = (((707 : ℤ) : ℝ) / ((2000 : ℤ) : ℝ)) * ‖n.toE‖ := by norm_num
  · -- `|n|² ≤ 2`, so `n` is `±eᵢ` or `±eᵢ±eⱼ`: use half-integer heights
    push_neg at hbig
    have hle2 : dot n n ≤ 2 := by omega
    obtain ⟨x, y, z⟩ := n
    simp only [dot] at hle2 hN1 ⊢
    -- coordinate bounds, and some coordinate vanishes
    have hbx : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> nlinarith [mul_self_nonneg y, mul_self_nonneg z]
    have hby : -1 ≤ y ∧ y ≤ 1 := by
      constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg z]
    have hbz : -1 ≤ z ∧ z ≤ 1 := by
      constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have hzero : x = 0 ∨ y = 0 ∨ z = 0 := by
      by_contra hc
      push_neg at hc
      nlinarith [one_le_sq hc.1, one_le_sq hc.2.1, one_le_sq hc.2.2]
    have hnz : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hn rfl
    have hpar : (x + y) % 2 = 1 ∨ (x + z) % 2 = 1 ∨ (y + z) % 2 = 1 := by omega
    -- round to the nearest half-integer
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = round (2 * s) := ⟨_, rfl⟩
    have hjs : |s - (j : ℝ)/2| ≤ 1/4 := by
      have h := abs_sub_round (2 * s)
      rw [← hj] at h
      rw [show s - (j : ℝ)/2 = (2 * s - j)/2 from by ring, abs_div]
      rw [show |(2:ℝ)| = 2 from by norm_num]
      linarith
    have hquart := quarter_lt (n := ⟨x, y, z⟩) (by simpa [dot] using hN1)
    rcases Int.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- integer height: the ball at the origin
      obtain ⟨N₀, hN₀⟩ := exists_dot_eq ⟨x, y, z⟩ hprim k
      refine ⟨⟨⟨0, 0, 0⟩, 707, 2000⟩, hB.1, N₀, ?_⟩
      simp only [dot] at hN₀ ⊢
      rw [hN₀, show (0:ℤ) * x + 0 * y + 0 * z = 0 from by ring]
      have : |s - (((0:ℤ):ℝ) / D + (k : ℝ))| = |s - (j : ℝ)/2| := by
        rw [hk]; push_cast; ring_nf
      rw [this]
      calc |s - (j : ℝ)/2| ≤ 1/4 := hjs
        _ < (707/2000 : ℝ) * ‖(⟨x, y, z⟩ : V3).toE‖ := hquart
        _ = (((707 : ℤ) : ℝ) / ((2000 : ℤ) : ℝ)) * _ := by norm_num
    · -- half-integer height: an FCC centre whose pairing is an odd multiple of 6
      rcases hpar with hp | hp | hp
      · obtain ⟨t, ht⟩ : ∃ t : ℤ, x + y = 2 * t + 1 := ⟨(x + y - 1)/2, by omega⟩
        obtain ⟨N₀, hN₀⟩ := exists_dot_eq ⟨x, y, z⟩ hprim (k - t)
        refine ⟨⟨⟨6, 6, 0⟩, 707, 2000⟩, hB.2.1, N₀, ?_⟩
        simp only [dot] at hN₀ ⊢
        rw [hN₀]
        have hc : (6 : ℤ) * x + 6 * y + 0 * z = 12 * t + 6 := by omega
        rw [hc]
        have : |s - (((12 * t + 6 : ℤ) : ℝ) / D + ((k - t : ℤ) : ℝ))| = |s - (j : ℝ)/2| := by
          rw [hk]; simp only [D]; push_cast; ring_nf
        rw [this]
        calc |s - (j : ℝ)/2| ≤ 1/4 := hjs
          _ < (707/2000 : ℝ) * ‖(⟨x, y, z⟩ : V3).toE‖ := hquart
          _ = (((707 : ℤ) : ℝ) / ((2000 : ℤ) : ℝ)) * _ := by norm_num
      · obtain ⟨t, ht⟩ : ∃ t : ℤ, x + z = 2 * t + 1 := ⟨(x + z - 1)/2, by omega⟩
        obtain ⟨N₀, hN₀⟩ := exists_dot_eq ⟨x, y, z⟩ hprim (k - t)
        refine ⟨⟨⟨6, 0, 6⟩, 707, 2000⟩, hB.2.2.1, N₀, ?_⟩
        simp only [dot] at hN₀ ⊢
        rw [hN₀]
        have hc : (6 : ℤ) * x + 0 * y + 6 * z = 12 * t + 6 := by omega
        rw [hc]
        have : |s - (((12 * t + 6 : ℤ) : ℝ) / D + ((k - t : ℤ) : ℝ))| = |s - (j : ℝ)/2| := by
          rw [hk]; simp only [D]; push_cast; ring_nf
        rw [this]
        calc |s - (j : ℝ)/2| ≤ 1/4 := hjs
          _ < (707/2000 : ℝ) * ‖(⟨x, y, z⟩ : V3).toE‖ := hquart
          _ = (((707 : ℤ) : ℝ) / ((2000 : ℤ) : ℝ)) * _ := by norm_num
      · obtain ⟨t, ht⟩ : ∃ t : ℤ, y + z = 2 * t + 1 := ⟨(y + z - 1)/2, by omega⟩
        obtain ⟨N₀, hN₀⟩ := exists_dot_eq ⟨x, y, z⟩ hprim (k - t)
        refine ⟨⟨⟨0, 6, 6⟩, 707, 2000⟩, hB.2.2.2, N₀, ?_⟩
        simp only [dot] at hN₀ ⊢
        rw [hN₀]
        have hc : (0 : ℤ) * x + 6 * y + 6 * z = 12 * t + 6 := by omega
        rw [hc]
        have : |s - (((12 * t + 6 : ℤ) : ℝ) / D + ((k - t : ℤ) : ℝ))| = |s - (j : ℝ)/2| := by
          rw [hk]; simp only [D]; push_cast; ring_nf
        rw [this]
        calc |s - (j : ℝ)/2| ≤ 1/4 := hjs
          _ < (707/2000 : ℝ) * ‖(⟨x, y, z⟩ : V3).toE‖ := hquart
          _ = (((707 : ℤ) : ℝ) / ((2000 : ℤ) : ℝ)) * _ := by norm_num


/-- **The one-dimensional covering along `n`.**  General `n`, by scaling to the primitive case. -/
theorem cover_line {B : List Ball} (hB : FccIn B) (n : V3) (hn : n ≠ ⟨0, 0, 0⟩) :
    ∀ s : ℝ, ∃ bl ∈ B, ∃ N₀ : V3,
      |s - ⟪(D : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((bl.rn : ℝ) / bl.rd) * ‖n.toE‖ := by
  intro s
  obtain ⟨n', g, hgpos, hx, hy, hz, hprim⟩ := exists_primitive n hn
  have hg0 : (0:ℝ) < (g : ℝ) := by exact_mod_cast hgpos
  have hn' : n' ≠ ⟨0, 0, 0⟩ := by
    intro h
    apply hn
    obtain ⟨a, b, c⟩ := n
    rw [h] at hx hy hz
    simp only at hx hy hz
    simp [hx, hy, hz]
  have hdot : ∀ m : V3, dot m n = g * dot m n' := by
    intro m; simp only [dot, hx, hy, hz]; ring
  have htoE : n.toE = (g : ℝ) • n'.toE := by
    ext i; fin_cases i <;> simp [V3.toE, hx, hy, hz] <;> push_cast <;> ring
  have hnorm : ‖n.toE‖ = (g : ℝ) * ‖n'.toE‖ := by
    rw [htoE, norm_smul, Real.norm_eq_abs, abs_of_pos hg0]
  obtain ⟨bl, hbl, N₀, hlt⟩ := cover_line_prim hB n' hn' hprim (s / g)
  refine ⟨bl, hbl, N₀, ?_⟩
  rw [inner_centre]
  have key : s - ((dot bl.c n : ℝ) / D + (dot N₀ n : ℝ))
      = (g : ℝ) * (s / g - ((dot bl.c n' : ℝ) / D + (dot N₀ n' : ℝ))) := by
    rw [hdot bl.c, hdot N₀]
    push_cast
    field_simp
  rw [key, abs_mul, abs_of_pos hg0, hnorm]
  calc (g : ℝ) * |s / g - ((dot bl.c n' : ℝ) / D + (dot N₀ n' : ℝ))|
      < (g : ℝ) * (((bl.rn : ℝ) / bl.rd) * ‖n'.toE‖) := by
        exact mul_lt_mul_of_pos_left hlt hg0
    _ = ((bl.rn : ℝ) / bl.rd) * ((g : ℝ) * ‖n'.toE‖) := by ring


/-- **Case `dim V(v) = 2`.**  `v` is irrational but lies in the rational plane `n^⊥`.

**Proved.**  The geometry is `line_meets_of_planar_of_cover` and the arithmetic it consumes is
`cover_line`, one-dimensional. -/
theorem line_meets_of_planar {B : List Ball} (hB : FccIn B)
    {v : E} {n : V3} (hn : n ≠ ⟨0, 0, 0⟩) (hperp : ⟪n.toE, v⟫ = 0)
    (hirr : ¬ ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE) (q : E) :
    ∃ b ∈ Config D B, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  have hv : v ≠ 0 := by
    rintro rfl
    exact hirr ⟨⟨1, 0, 0⟩, 0, by decide, by simp⟩
  have hnE : n.toE ≠ 0 := fun h => hn (toE_eq_zero h)
  exact line_meets_of_planar_of_cover hv hirr hnE hperp (cover_line hB n hn) q

def V3.neg (p : V3) : V3 := ⟨-p.x, -p.y, -p.z⟩

@[simp] lemma toE_neg (p : V3) : (V3.neg p).toE = -p.toE := by
  ext i; fin_cases i <;> simp [V3.neg, V3.toE] <;> push_cast <;> ring

/-- A line does not care how its direction is scaled. -/
lemma meets_of_smul {u z : E} {a r : ℝ} {q : E} (ha : a ≠ 0)
    (h : ∃ t : ℝ, dist (q + t • u) z < r) : ∃ t : ℝ, dist (q + t • (a • u)) z < r := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t / a, by rwa [smul_smul, div_mul_cancel₀ _ ha]⟩

/-- **The rational case, when the direction is one the certificate checked.**  Nothing is missing
here: `dirs_meet` settles it, and a line does not care how its direction is scaled. -/
theorem line_meets_of_mem_dirs {B : List Ball} (hM : MeetsDirs B)
    {v : E} {p : V3} {c : ℝ} (hc : c ≠ 0) (hv : v = c • p.toE)
    (hmem : ∃ d ∈ dirs, d.p = p ∨ d.p = V3.neg p) (q : E) :
    ∃ b ∈ Config D B, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  obtain ⟨d, hd, hdp⟩ := hmem
  obtain ⟨bl, hbl, N, t, ht⟩ := hM d hd q
  refine ⟨((D : ℝ)⁻¹ • bl.c.toE + N.toE, (bl.rn : ℝ) / bl.rd), ⟨bl, hbl, N, rfl⟩, ?_⟩
  rcases hdp with h | h
  · subst hv
    exact meets_of_smul hc ⟨t, by rwa [h] at ht⟩
  · subst hv
    refine meets_of_smul hc ?_
    refine ⟨-t, ?_⟩
    have : p.toE = -d.p.toE := by rw [h]; simp
    rw [this, smul_neg, neg_smul, neg_neg]
    exact ht


lemma norm_sq_smul_add_smul {U W : E} (h : ⟪U, W⟫ = 0) (α β : ℝ) :
    ‖α • U + β • W‖ ^ 2 = α ^ 2 * ‖U‖ ^ 2 + β ^ 2 * ‖W‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **Babai's bound, abstractly.**  Round the second coordinate first, orthogonalise, round the
first: the result is within `½√(‖U‖² + ‖π_U V‖²)` of `y`.

Sharp where rounding both coordinates independently loses a factor up to `√2`, and it is exactly
the fibre bound `½√(|w|⁻² + ℓ²)` in the proof of Theorem A′ -- the two are the same argument. -/
theorem exists_round_near (U V : E) {y : E} {a b : ℝ} (hy : y = a • U + b • V) :
    ∃ k m : ℤ, 4 * ‖y - ((k : ℝ) • U + (m : ℝ) • V)‖ ^ 2 ≤ ‖U‖ ^ 2 + ‖projP U V‖ ^ 2 := by
  set W : E := projP U V with hW
  set c : ℝ := ⟪V, U⟫ / ⟪U, U⟫ with hc
  have hVsplit : V = W + c • U := by rw [hW, hc, projP]; abel
  have hUW : ⟪U, W⟫ = 0 := inner_projP_left U V
  refine ⟨round (a + (b - round b) * c), round b, ?_⟩
  set m : ℤ := round b with hm
  set k : ℤ := round (a + (b - m) * c) with hk
  rw [hy, hVsplit]
  have hsplit : (a • U + b • (W + c • U)) - ((k : ℝ) • U + (m : ℝ) • (W + c • U))
      = (a + (b - m) * c - k) • U + (b - m) • W := by module
  rw [hsplit, norm_sq_smul_add_smul hUW]
  have h1 : (a + (b - m) * c - k) ^ 2 ≤ 1/4 := by
    have h := abs_sub_round (a + (b - m) * c)
    rw [← hk] at h
    nlinarith [abs_nonneg (a + (b - m) * c - k), sq_abs (a + (b - m) * c - k)]
  have h2 : (b - (m : ℝ)) ^ 2 ≤ 1/4 := by
    have h := abs_sub_round b
    rw [← hm] at h
    nlinarith [abs_nonneg (b - (m : ℝ)), sq_abs (b - (m : ℝ))]
  have hu2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖U‖)
  have hw2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖W‖)
  linarith


lemma projP_smul_smul (a : ℝ) (U V : E) : projP (a • U) (a • V) = a • projP U V := by
  by_cases ha : a = 0
  · simp [ha, projP]
  · simp only [projP, real_inner_smul_left, real_inner_smul_right, smul_smul, smul_sub]
    congr 1
    field_simp

/-- **Half-integer points are configuration centres.**  Every `w/2` with `w` an integer vector of
even coordinate sum -- that is, every point of the FCC lattice -- is `D⁻¹cᵢ + N` for one of the
four FCC balls and an integer translate.  The four cases are the four parity patterns. -/
lemma fcc_centre {B : List Ball} (hB : FccIn B) (w : V3) (heven : (w.x + w.y + w.z) % 2 = 0) :
    ∃ bl ∈ B, bl.rn = 707 ∧ bl.rd = 2000 ∧
      ∃ N : V3, (D : ℝ)⁻¹ • bl.c.toE + N.toE = (2 : ℝ)⁻¹ • w.toE := by
  obtain ⟨x, y, z⟩ := w
  simp only at heven ⊢
  rcases Int.even_or_odd x with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases Int.even_or_odd y with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      rcases Int.even_or_odd z with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
        subst hi <;> subst hj <;> subst hl
  · exact ⟨⟨⟨0,0,0⟩, 707, 2000⟩, hB.1, rfl, rfl, ⟨i, j, l⟩,
      by ext m; fin_cases m <;> simp [V3.toE, D] <;> push_cast <;> ring⟩
  · omega
  · omega
  · exact ⟨⟨⟨0,6,6⟩, 707, 2000⟩, hB.2.2.2, rfl, rfl, ⟨i, j, l⟩,
      by ext m; fin_cases m <;> simp [V3.toE, D] <;> push_cast <;> ring⟩
  · omega
  · exact ⟨⟨⟨6,0,6⟩, 707, 2000⟩, hB.2.2.1, rfl, rfl, ⟨i, j, l⟩,
      by ext m; fin_cases m <;> simp [V3.toE, D] <;> push_cast <;> ring⟩
  · exact ⟨⟨⟨6,6,0⟩, 707, 2000⟩, hB.2.1, rfl, rfl, ⟨i, j, l⟩,
      by ext m; fin_cases m <;> simp [V3.toE, D] <;> push_cast <;> ring⟩
  · omega


/-- **A′'s conclusion over the FCC lattice.**  If two integer vectors of even coordinate sum
complete `p` to a basis of `ℝ³` and their *halved* projections are short, the FCC balls already
block every line of direction `p`.  The certificate is not consulted.

`16 ρ²` rather than `4 ρ²` because the lattice in play is generated by `π_p u / 2` and
`π_p v / 2` -- the FCC centres are half-integer points. -/
theorem line_meets_of_short_fcc {Bs : List Ball} (hFCC : FccIn Bs)
    {p u v : V3} (hp0 : p ≠ ⟨0, 0, 0⟩) (hdet : det3 p u v ≠ 0)
    (hu : (u.x + u.y + u.z) % 2 = 0) (hv : (v.x + v.y + v.z) % 2 = 0)
    (hshort : ‖projP p.toE u.toE‖ ^ 2 + ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
      < 16 * ((707 : ℝ) / 2000) ^ 2) (q : E) :
    ∃ b ∈ Config D Bs, ∃ t : ℝ, dist (q + t • p.toE) b.1 < b.2 := by
  have hpE : p.toE ≠ 0 := fun h => hp0 (toE_eq_zero h)
  have hp : ⟪p.toE, p.toE⟫ ≠ 0 := fun h => hpE (inner_self_eq_zero.1 h)
  have hdne : dete p.toE u.toE v.toE ≠ 0 := by rw [dete_toE]; exact_mod_cast hdet
  set U : E := projP p.toE u.toE with hUdef
  set V : E := projP p.toE v.toE with hVdef
  set y : E := projP p.toE q with hydef
  set A : ℝ := dete p.toE q v.toE / dete p.toE u.toE v.toE with hA
  set B : ℝ := dete p.toE u.toE q / dete p.toE u.toE v.toE with hB
  have hycoord : y = A • U + B • V := by rw [hydef, projP_mem_span hdne hp q]; rfl
  have hy2 : y = (2 * A) • ((2:ℝ)⁻¹ • U) + (2 * B) • ((2:ℝ)⁻¹ • V) := by rw [hycoord]; module
  obtain ⟨k, m, hkm⟩ := exists_round_near ((2:ℝ)⁻¹ • U) ((2:ℝ)⁻¹ • V) hy2
  -- rewrite the Babai bound in terms of the full-scale basis
  have hgs : projP ((2:ℝ)⁻¹ • U) ((2:ℝ)⁻¹ • V) = (2:ℝ)⁻¹ • projP U V := projP_smul_smul _ _ _
  have habs : |(2:ℝ)⁻¹| = 2⁻¹ := abs_of_pos (by norm_num)
  have hnU : ‖(2:ℝ)⁻¹ • U‖ ^ 2 = ‖U‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, habs, mul_pow]
    ring_nf
  have hnW : ‖(2:ℝ)⁻¹ • projP U V‖ ^ 2 = ‖projP U V‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, habs, mul_pow]
    ring_nf
  rw [hgs, hnU, hnW] at hkm
  have hlt : ‖y - ((k : ℝ) • ((2:ℝ)⁻¹ • U) + (m : ℝ) • ((2:ℝ)⁻¹ • V))‖ < (707 : ℝ) / 2000 := by
    have hsq : ‖y - ((k : ℝ) • ((2:ℝ)⁻¹ • U) + (m : ℝ) • ((2:ℝ)⁻¹ • V))‖ ^ 2
        < ((707 : ℝ) / 2000) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  -- the lattice point is an FCC centre
  set w : V3 := V3.add (V3.zsmul k u) (V3.zsmul m v) with hw
  have hweven : (w.x + w.y + w.z) % 2 = 0 := by
    have hsum : w.x + w.y + w.z = k * (u.x + u.y + u.z) + m * (v.x + v.y + v.z) := by
      simp only [hw, V3.add, V3.zsmul]; ring
    obtain ⟨su, hsu⟩ : ∃ su, u.x + u.y + u.z = 2 * su := ⟨(u.x + u.y + u.z) / 2, by omega⟩
    obtain ⟨sv, hsv⟩ : ∃ sv, v.x + v.y + v.z = 2 * sv := ⟨(v.x + v.y + v.z) / 2, by omega⟩
    rw [hsum, hsu, hsv, show k * (2 * su) + m * (2 * sv) = 2 * (k * su + m * sv) from by ring]
    exact Int.mul_emod_right 2 _
  obtain ⟨bl, hbl, hrn, hrd, N, hN⟩ := fcc_centre hFCC w hweven
  refine ⟨((D : ℝ)⁻¹ • bl.c.toE + N.toE, (bl.rn : ℝ) / bl.rd), ⟨bl, hbl, N, rfl⟩, ?_⟩
  refine (line_meets_ball_iff hp q _ _).2 ?_
  have hcentre : projP p.toE ((D : ℝ)⁻¹ • bl.c.toE + N.toE)
      = (k : ℝ) • ((2:ℝ)⁻¹ • U) + (m : ℝ) • ((2:ℝ)⁻¹ • V) := by
    rw [hN, hw, projP_smul, toE_add, toE_zsmul, toE_zsmul, projP_add, projP_smul, projP_smul]
    module
  rw [projP_sub, ← hydef, hcentre, hrn, hrd]
  push_cast
  exact hlt


/-- **Base times height is area.**  The Gram–Schmidt height of `V` over `U`, squared and scaled by
`‖U‖²`, is the Gram determinant. -/
lemma norm_sq_gs (U V : E) (hU : ⟪U, U⟫ ≠ 0) :
    ‖U‖ ^ 2 * ‖projP U V‖ ^ 2 = ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫ ^ 2 := by
  have h := inner_projP U V V hU
  have hgs : ‖projP U V‖ ^ 2 = ‖V‖ ^ 2 - ⟪V, U⟫ * ⟪V, U⟫ / ⟪U, U⟫ := by
    rw [← real_inner_self_eq_norm_sq, h, ← real_inner_self_eq_norm_sq]
  have hUU : ‖U‖ ^ 2 = ⟪U, U⟫ := (real_inner_self_eq_norm_sq U).symm
  rw [hgs, hUU, real_inner_comm U V]
  field_simp

/-- **Hermite in dimension 2, as algebra.**  A Gauss-reduced pair has angle at least 60°, so its
Gram determinant is at least `3/4` of the product of the squared lengths.

No measure theory, and no Minkowski: `⟨U,V⟩² ≤ ‖U‖⁴/4 ≤ ‖U‖²‖V‖²/4`. -/
lemma gram_ge_of_reduced {U V : E} (hred : 2 * |⟪U, V⟫| ≤ ‖U‖ ^ 2) (hle : ‖U‖ ≤ ‖V‖) :
    (3/4) * (‖U‖ ^ 2 * ‖V‖ ^ 2) ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫ ^ 2 := by
  have h1 : ⟪U, V⟫ ^ 2 ≤ ‖U‖ ^ 4 / 4 := by
    have := abs_nonneg ⟪U, V⟫
    nlinarith [sq_abs ⟪U, V⟫, sq_nonneg ‖U‖]
  have hUV2 : ‖U‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    have h3 := norm_nonneg U; have h4 := norm_nonneg V; nlinarith
  have h2 : ‖U‖ ^ 4 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hUV2 (sq_nonneg ‖U‖); nlinarith
  linarith

/-- **The Hermite bound in the form the enumeration uses.**  For a reduced pair, the shorter
length to the fourth is at most `4/3` of the squared area. -/
lemma norm_pow_four_le_of_reduced {U V : E} (hred : 2 * |⟪U, V⟫| ≤ ‖U‖ ^ 2) (hle : ‖U‖ ≤ ‖V‖) :
    ‖U‖ ^ 4 ≤ (4/3) * (‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫ ^ 2) := by
  have h := gram_ge_of_reduced hred hle
  have hUV2 : ‖U‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    have h3 := norm_nonneg U; have h4 := norm_nonneg V; nlinarith
  have h2 : ‖U‖ ^ 4 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hUV2 (sq_nonneg ‖U‖); nlinarith
  linarith


/-- **The covolume, as an integer identity.**  `AC − B² = ⟪p,p⟫ · det(p,u,v)²`.  Since
`A, B, C` are `⟪p,p⟫` times the Gram matrix of `π_p u, π_p v`, this says the projected lattice has
covolume `|det| / |p|` -- and it is a polynomial identity in the nine coordinates, so `ring`
proves it. -/
lemma gram_det (p u v : V3) :
    (gram p u v).1 * (gram p u v).2.2 - (gram p u v).2.1 ^ 2 = dot p p * det3 p u v ^ 2 := by
  simp only [gram, dot, det3]
  ring


/-- **The covolume of the projected lattice.**  `‖π_p u‖ · ‖gs‖ = |det(p,u,v)| / |p|`.

Squared and cleared of roots.  This is Theorem A′'s `covol(L) = ℓ/|w|` made explicit, and with
`gram_det` it is an integer identity underneath. -/
theorem norm_sq_gs_eq (p u v : V3) (hp : 0 < dot p p) (hd : det3 p u v ≠ 0) :
    ‖projP p.toE u.toE‖ ^ 2 * ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
      = (det3 p u v : ℝ) ^ 2 / (dot p p : ℝ) := by
  have hpR : (0:ℝ) < (dot p p : ℝ) := by exact_mod_cast hp
  have hpne : dot p p ≠ 0 := hp.ne'
  set U : E := projP p.toE u.toE with hU
  set V : E := projP p.toE v.toE with hV
  set A : ℝ := ((gram p u v).1 : ℝ) with hA
  set B : ℝ := ((gram p u v).2.1 : ℝ) with hB
  set C : ℝ := ((gram p u v).2.2 : ℝ) with hC
  have hgA : (dot p p : ℝ) * ‖U‖ ^ 2 = A := by
    have := gram_bridge p u v hpne 1 0; simpa using this
  have hgC : (dot p p : ℝ) * ‖V‖ ^ 2 = C := by
    have := gram_bridge p u v hpne 0 1; simpa using this
  have hgB : (dot p p : ℝ) * ⟪U, V⟫ = B := by
    have h11 := gram_bridge p u v hpne 1 1
    have hexp : ‖(1:ℝ) • U + (1:ℝ) • V‖ ^ 2 = ‖U‖ ^ 2 + 2 * ⟪U, V⟫ + ‖V‖ ^ 2 := by
      simp only [one_smul]; rw [norm_add_sq_real]
    rw [hexp] at h11
    norm_num at h11
    linear_combination (h11 - hgA - hgC) / 2
  have hdet : A * C - B ^ 2 = (dot p p : ℝ) * (det3 p u v : ℝ) ^ 2 := by
    rw [hA, hB, hC]; exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (gram_det p u v)
  have hdR : ((det3 p u v : ℝ)) ≠ 0 := by exact_mod_cast hd
  have hUU : ⟪U, U⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    intro h
    rw [h, mul_zero] at hgA
    have hA0 : A = 0 := hgA.symm
    rw [hA0, zero_mul] at hdet
    nlinarith [sq_nonneg B, mul_pos hpR (sq_pos_of_ne_zero hdR)]
  rw [norm_sq_gs U V hUU]
  have hAe : ‖U‖ ^ 2 = A / (dot p p : ℝ) := by field_simp; linarith [hgA]
  have hCe : ‖V‖ ^ 2 = C / (dot p p : ℝ) := by field_simp; linarith [hgC]
  have hBe : ⟪U, V⟫ = B / (dot p p : ℝ) := by field_simp; linarith [hgB]
  rw [hAe, hCe, hBe]
  field_simp
  linear_combination hdet


/-! ### What the index set has to contain

Theorem A′ reaches every primitive direction with `pp ≥ 3`, and `pp ≥ 6` when the coordinate sum
is even.  The complement is `pp ≤ 2` — the ⟨100⟩ and ⟨110⟩ families, nine directions up to sign,
all of them in the index set — together with `pp = 4`, which no primitive vector attains. -/

/-- The `p`-fields of the certified directions. -/
def dirsP : List V3 := dirs.map Dir.p

lemma exists_dir_of_mem_dirsP {p : V3} (h : p ∈ dirsP ∨ V3.neg p ∈ dirsP) :
    ∃ d ∈ dirs, d.p = p ∨ d.p = V3.neg p := by
  rcases h with h | h <;> obtain ⟨d, hd, hdp⟩ := List.mem_map.mp h
  · exact ⟨d, hd, Or.inl hdp⟩
  · exact ⟨d, hd, Or.inr hdp⟩

/-- **The short directions are all certified.**  Every nonzero `p` with `⟪p,p⟫ ≤ 2` is one of the
49, up to sign.  This is where the certificate is genuinely needed: for `p = (0,0,1)` the
projected FCC lattice is `½ℤ²`, whose Babai quantity is exactly `2` against `16ρ² = 1.999396`. -/
lemma mem_dirs_of_dot_le_two {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩) (hle : dot p p ≤ 2) :
    ∃ d ∈ dirs, d.p = p ∨ d.p = V3.neg p := by
  refine exists_dir_of_mem_dirsP ?_
  obtain ⟨x, y, z⟩ := p
  simp only [dot] at hle
  have hsx := mul_self_nonneg x
  have hsy := mul_self_nonneg y
  have hsz := mul_self_nonneg z
  have bx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have by' : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have bz : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨bx1, bx2⟩ := bx; obtain ⟨by1, by2⟩ := by'; obtain ⟨bz1, bz2⟩ := bz
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    first
      | exact absurd rfl hp0
      | decide

/-- **No primitive vector has `⟪p,p⟫ = 4`.**  `4 = 4+0+0` is the only representation, and its
vectors are `±2eᵢ`. -/
lemma dot_ne_four {p : V3} (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) :
    dot p p ≠ 4 := by
  intro hq
  obtain ⟨x, y, z⟩ := p
  simp only [dot] at hq
  simp only at hprim
  have hsx := mul_self_nonneg x
  have hsy := mul_self_nonneg y
  have hsz := mul_self_nonneg z
  have bx : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have by' : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have bz : -2 ≤ z ∧ z ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨bx1, bx2⟩ := bx; obtain ⟨by1, by2⟩ := by'; obtain ⟨bz1, bz2⟩ := bz
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    first
      | omega
      | (revert hprim; decide)

/-- **Theorem A′.**  A primitive direction outside the index set admits a pair `u, v` of integer
vectors of even coordinate sum — that is, of the FCC lattice doubled — completing `p` to a basis
of `ℝ³` and short in Babai's sense.  **No balls, no lines, no quadtrees, no `Config`**: `p` and
the FCC lattice alone.

The proof is `Hermite.exists_good_pair`, which is integer arithmetic throughout: Bezout for a
unimodular completion, a parity fix for the determinant `±1` or `±2`, the minimum of `A` over
valid pairs in place of a reduction algorithm, and Hermite's `3A² ≤ 4·pp·d²` out of the covolume
identity `AC − B² = pp·d²`.  What is transported to the reals here is only the last step: the
Babai quantity of `line_meets_of_short_fcc` is `A/pp + d²/A`, by `gram_bridge` and
`norm_sq_gs_eq`, so `16ρ²` with `ρ = 707/2000` is the integer inequality

    250000·(A² + d²·pp) < 499849·A·pp .

Measured (`code/check_babai.py`, `results/check-babai.out`): over every primitive `p` with
`|p|² ≤ 16` outside the index set the Gauss-reduced basis gives a Babai bound of at most `0.2958`
against `ρ = 0.3535` — a 16.3% margin. -/
theorem short_fcc_pair {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩)
    (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hnot : ¬ ∃ d ∈ dirs, d.p = p ∨ d.p = V3.neg p) :
    ∃ u v : V3, det3 p u v ≠ 0 ∧ (u.x + u.y + u.z) % 2 = 0 ∧ (v.x + v.y + v.z) % 2 = 0 ∧
      ‖projP p.toE u.toE‖ ^ 2 + ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
        < 16 * ((707 : ℝ) / 2000) ^ 2 := by
  -- (i) the two arithmetic hypotheses, from membership in the index set
  have hpp3 : 3 ≤ dot p p := by
    by_contra h
    exact hnot (mem_dirs_of_dot_le_two hp0 (by omega))
  have hpp6 : evenSum p → 6 ≤ dot p p := by
    intro hev
    have h4 := dot_ne_four hprim
    have hpar := dot_self_parity p
    have hs : (p.x + p.y + p.z) % 2 = 0 := hev
    omega
  obtain ⟨u, v, hu, hv, hdne, hA0, hineq⟩ := exists_good_pair hprim hpp3 hpp6
  refine ⟨u, v, hdne, hu, hv, ?_⟩
  -- (ii) the bridge: the Babai quantity is `A/pp + d²/A`
  have hppne : dot p p ≠ 0 := by omega
  have hppR : (0 : ℝ) < ((dot p p : ℤ) : ℝ) := by exact_mod_cast (by omega : (0:ℤ) < dot p p)
  have hAR : (0 : ℝ) < ((qv p u : ℤ) : ℝ) := by exact_mod_cast hA0
  have hX : ‖projP p.toE u.toE‖ ^ 2 = ((qv p u : ℤ) : ℝ) / ((dot p p : ℤ) : ℝ) := by
    have h := gram_bridge p u v hppne 1 0
    simp only [one_smul, zero_smul, add_zero] at h
    rw [eq_div_iff hppR.ne', mul_comm]
    rw [qv_eq_gram p u v]
    simpa using h
  have hprod := norm_sq_gs_eq p u v (by omega) hdne
  have hY : ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
      = ((det3 p u v : ℤ) : ℝ) ^ 2 / ((qv p u : ℤ) : ℝ) := by
    rw [hX] at hprod
    rw [eq_div_iff hAR.ne']
    field_simp at hprod
    linarith
  rw [hX, hY]
  -- (iii) and the inequality it has to satisfy is the integer one
  have key : 250000 * (((qv p u : ℤ) : ℝ) * ((qv p u : ℤ) : ℝ)
      + ((det3 p u v : ℤ) : ℝ) * ((det3 p u v : ℤ) : ℝ) * ((dot p p : ℤ) : ℝ))
      < 499849 * (((qv p u : ℤ) : ℝ) * ((dot p p : ℤ) : ℝ)) := by exact_mod_cast hineq
  rw [div_add_div _ _ hppR.ne' hAR.ne', div_lt_iff₀ (by positivity)]
  nlinarith [key, hppR, hAR]

/-- **Case `dim V(v) = 1`, outside the index set.**  Now a corollary. -/
theorem line_meets_of_not_mem_dirs {B : List Ball} (hB : FccIn B) {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩)
    (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hnot : ¬ ∃ d ∈ dirs, d.p = p ∨ d.p = V3.neg p) (q : E) :
    ∃ b ∈ Config D B, ∃ t : ℝ, dist (q + t • p.toE) b.1 < b.2 := by
  obtain ⟨u, v, hdet, hu, hv, hshort⟩ := short_fcc_pair hp0 hprim hnot
  exact line_meets_of_short_fcc hB hp0 hdet hu hv hshort q

theorem line_meets_of_rational {B : List Ball} (hB : FccIn B) (hM : MeetsDirs B)
    {v : E} (hv : v ≠ 0)
    (hrat : ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE) (q : E) :
    ∃ b ∈ Config D B, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  obtain ⟨p, c, hp0, hvc⟩ := hrat
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hvc
    exact hv hvc
  -- reduce the direction to a primitive integer vector
  obtain ⟨p', g, hgpos, hx, hy, hz, hprim⟩ := exists_primitive p hp0
  have hg0 : (0:ℝ) < (g : ℝ) := by exact_mod_cast hgpos
  have hp'0 : p' ≠ ⟨0, 0, 0⟩ := by
    intro h
    apply hp0
    obtain ⟨a, b, c'⟩ := p
    rw [h] at hx hy hz
    simp only at hx hy hz
    simp [hx, hy, hz]
  have htoE : p.toE = (g : ℝ) • p'.toE := by
    ext i; fin_cases i <;> simp [V3.toE, hx, hy, hz] <;> push_cast <;> ring
  have hvc' : v = (c * g) • p'.toE := by rw [hvc, htoE, smul_smul]
  have hcg : c * (g : ℝ) ≠ 0 := mul_ne_zero hc hg0.ne'
  by_cases hmem : ∃ d ∈ dirs, d.p = p' ∨ d.p = V3.neg p'
  · exact line_meets_of_mem_dirs hM hcg hvc' hmem q
  · obtain ⟨b, hb, ht⟩ := line_meets_of_not_mem_dirs hB hp'0 hprim hmem q
    exact ⟨b, hb, by rw [hvc']; exact meets_of_smul hcg ht⟩


/-- **PAPER THEOREM 1, second half.**  Every line of `ℝ³` meets a ball of the configuration.

The case split is on whether some nonzero integer vector is orthogonal to `v`, and then on
whether `v` is rational.  Cases `dim V(v) = 3` and `dim V(v) = 2` are **proved**; only the
rational case -- the certificate's own, where what is missing is the completeness of the index
set -- is still open. -/
theorem every_line_blocked {B : List Ball} (hB : FccIn B) (hM : MeetsDirs B)
    (q : E) {v : E} (hv : v ≠ 0) :
    ∃ b ∈ Config D B, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  by_cases hirr : ∀ m : Fin 3 → Int, (∑ i, (m i : ℝ) * v i) = 0 → m = 0
  · -- dim V(v) = 3 : totally irrational, blocked by the very first ball
    refine line_meets_of_irrational (D := D) (by decide)
      (bl := ⟨⟨0, 0, 0⟩, 707, 2000⟩) (hB.1) (by norm_num) hirr q
  · -- otherwise some nonzero integer vector is orthogonal to `v`
    push Not at hirr
    obtain ⟨m, hm0, hmne⟩ := hirr
    have hn : V3.ofFin m ≠ ⟨0, 0, 0⟩ := by
      intro h
      apply hmne
      have h0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by
        simpa [V3.ofFin, V3.mk.injEq] using h
      funext i
      fin_cases i
      · simpa using h0.1
      · simpa using h0.2.1
      · simpa using h0.2.2
    have hperp : ⟪(V3.ofFin m).toE, v⟫ = 0 := by
      rw [PiLp.inner_apply]
      simpa [Fin.sum_univ_three, mul_comm] using hm0
    by_cases hrat : ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE
    · exact line_meets_of_rational hB hM hv hrat q
    · exact line_meets_of_planar hB hn hperp hrat q


/-- The configuration of `Data.lean` contains the FCC family. -/
theorem fccIn_balls : FccIn balls :=
  ⟨by simp [balls], by simp [balls], by simp [balls], by simp [balls]⟩

/-- ...and its certificate blocks every direction of the index set. -/
theorem meetsDirs_balls : MeetsDirs balls := fun d hd q => dirs_meet hd q

/-- **FINITE HORIZON, the whole statement**, for the earlier 19-ball table of `Data.lean` (not in the
paper).  The scatterers are pairwise disjoint, and **no line of `ℝ³` is free**: every line meets the
`ℤ³`-periodic union of balls.  Disjointness is `config_disjoint`
(62208 kernel-checked comparisons); the blocking is `every_line_blocked`, whose three cases are
Kronecker for the totally irrational directions, the hull's structure plus a one-dimensional
covering for the planar ones, and — for the rational ones — the quadtree certificate on the 49
directions of the index set together with the bound of `Hermite.lean` (`short_fcc_pair`) on all the others. -/
theorem finite_horizon :
    (∀ x ∈ Config D balls, ∀ y ∈ Config D balls, x ≠ y → x.2 + y.2 < dist x.1 y.1)
    ∧ (∀ (q v : E), v ≠ 0 → ¬ FreeLine (Config D balls) q v) := by
  refine ⟨fun _ hx _ hy hne => config_disjoint hx hy hne, fun q v hv hfree => ?_⟩
  obtain ⟨b, hb, t, ht⟩ := every_line_blocked fccIn_balls meetsDirs_balls q hv
  exact hfree b hb t ht

-- The trusted base.  `sorryAx` must not appear, nor `Lean.ofReduceBool`.
#print axioms finite_horizon

/-! ### Negative controls

A vacuous theorem compiles as readily as a true one.  The two hypotheses of `key_inequality`
that came out of the FCC lattice are shown load-bearing here, by exhibiting the arithmetic that
fails without them — and both failures are real directions, not artefacts. -/

-- (a) `pp ≥ 3` is load-bearing, and the case it excludes is ⟨100⟩: for `p = (0,0,1)` the
--     projected FCC lattice is `½ℤ²` with `A = pp = d = 1`, and the Babai quantity is exactly
--     `2`, against `16ρ² = 499849/250000 = 1.999396`.  The margin is 0.03%, and it is why the
--     certificate carries those directions.
example : ¬ (250000 * (1 * 1 + 1 * 1 * 1) < 499849 * (1 * 1)) := by decide
example : dot (⟨0, 0, 1⟩ : V3) (⟨0, 0, 1⟩ : V3) = 1 ∧ (⟨0, 0, 1⟩ : V3) ∈ dirsP := by decide

-- (b) `A ≥ 3` in the even case is load-bearing — this is the whole gain of the four FCC balls
--     over the single ball at the origin.  With `A = 2, pp = 6, d = 2` the inequality fails.
example : ¬ (250000 * (2 * 2 + 2 * 2 * 6) < 499849 * (2 * 6)) := by decide

-- (c) The ⟨110⟩ directions, excluded as `pp = 2`, are in the index set, and so is every other
--     direction of squared length at most two.
example : (⟨1, 1, 0⟩ : V3) ∈ dirsP ∧ (⟨1, -1, 0⟩ : V3) ∈ dirsP ∧ (⟨1, 0, 0⟩ : V3) ∈ dirsP := by
  decide

-- (d) The bound of `Hermite.lean` is not vacuous: `(1,-4,-3)` is primitive, outside the index set, and the pair
--     the proof produces for it satisfies (★) with room to spare.
example : ¬ ((⟨1, -4, -3⟩ : V3) ∈ dirsP ∨ V3.neg (⟨1, -4, -3⟩ : V3) ∈ dirsP) := by decide

end

end Horizon
