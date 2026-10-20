/-
  Kronecker's theorem in dimension >= 2.

  Everything else in this development is finite arithmetic given meaning.  This file is the one
  piece that is genuinely infinitary, and the one Mathlib does not have: `dense_or_cyclic` in
  `Mathlib/Topology/Algebra/Order/Archimedean.lean` classifies subgroups of R, and nothing
  classifies subgroups of R^n for n >= 2.

  The case split of Section 4.5 of the paper needs exactly this: for a lattice L in a
  subspace W and v in W, the line {t v} is dense mod L in W/L as soon as v satisfies no integer
  relation.  In d = 3 that bites only for totally irrational directions, but it bites.

  The route is Bourbaki's, and it is elementary -- no Pontryagin duality, no Fourier analysis:

    A. a closed subgroup with arbitrarily small nonzero elements contains a LINE.  The proof is
       one compactness argument: normalise the small elements to the unit sphere, extract a limit
       direction u, and walk to any t along the line in steps of size ||h_k|| -> 0.
    B. so the maximal subspace V contained in a closed subgroup H is nonzero unless H is discrete.
    C. modulo V, H is discrete, hence a Z-lattice (Mathlib's `ZLattice` supplies this).
    D. a lattice of positive rank has a nonzero dual vector, giving a functional integral on H
       and zero on V.
    E. Kronecker: if the closure of Z^n + R a were proper, D produces an integer relation on a.

  All five steps are done: `dense_lineGroup` is Kronecker's theorem in every dimension, with no
  `sorry` and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.

  The form used in the case split -- density modulo `Z^d` in a translate of the lattice subspace
  orthogonal to the integer normals -- is derived from it in `Reduction.lean` (d = 3) and
  `D4/Hull.lean` (any dimension).
-/

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Horizon.Kronecker

open Filter Topology Metric Submodule Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### A. A closed subgroup with small elements contains a line -/

/-- **The crux.**  If a closed subgroup `H` of a finite-dimensional real normed space has nonzero
elements of arbitrarily small norm, it contains a whole line through the origin.

This is the only place compactness is used, and it is what `dense_or_cyclic` does by hand in
dimension one (where the unit sphere is `{-1, 1}` and no limit direction is needed). -/
theorem exists_line_of_small_elements {H : AddSubgroup E} (hc : IsClosed (H : Set E))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ h ∈ H, h ≠ 0 ∧ ‖h‖ < ε) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ t : ℝ, t • u ∈ H := by
  -- nonzero elements of `H` with `‖h k‖ < 1/(k+1)`
  choose h hfH hf0 hflt using fun k : ℕ => hsmall (1 / (k + 1)) (by positivity)
  have hnorm_pos : ∀ k, 0 < ‖h k‖ := fun k => norm_pos_iff.2 (hf0 k)
  have hnorm_to0 : Tendsto (fun k => ‖h k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => (hnorm_pos k).le) (fun k => (hflt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- normalise onto the unit sphere, compact because `E` is finite dimensional
  set u : ℕ → E := fun k => ‖h k‖⁻¹ • h k with hu
  have husphere : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := by
    intro k
    simp [hu, norm_smul, abs_of_pos (inv_pos.2 (hnorm_pos k)),
      inv_mul_cancel₀ (hnorm_pos k).ne']
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq husphere
  refine ⟨w, mem_sphere_zero_iff_norm.1 hw, fun t => ?_⟩
  -- walk to `t` along the limit direction in steps of size `‖h (φ k)‖ → 0`
  set m : ℕ → ℤ := fun k => ⌊t / ‖h (φ k)‖⌋ with hm
  set s : ℕ → ℝ := fun k => (m k : ℝ) * ‖h (φ k)‖ with hs
  -- each step lands in `H`: it is an integer multiple of `h (φ k)`
  have hstep : ∀ k, s k • u (φ k) ∈ H := by
    intro k
    have hne := (hnorm_pos (φ k)).ne'
    have hrw : s k • u (φ k) = (m k) • h (φ k) := by
      rw [hs, hu]
      simp only [smul_smul]
      rw [← Int.cast_smul_eq_zsmul ℝ (m k) (h (φ k))]
      congr 1
      field_simp
    rw [hrw]
    exact H.zsmul_mem (hfH (φ k)) (m k)
  -- the scalars converge to `t`, because the step size does not exceed `‖h (φ k)‖`
  have hbound : ∀ k, ‖s k - t‖ ≤ ‖h (φ k)‖ := by
    intro k
    have hpos := hnorm_pos (φ k)
    have h1 : (m k : ℝ) ≤ t / ‖h (φ k)‖ := Int.floor_le _
    have h2 : t / ‖h (φ k)‖ < (m k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [Real.norm_eq_abs, abs_le]
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    constructor <;> [nlinarith; nlinarith]
  have hs_to_t : Tendsto s atTop (𝓝 t) := by
    have : Tendsto (fun k => s k - t) atTop (𝓝 0) :=
      squeeze_zero_norm hbound (hnorm_to0.comp hφ.tendsto_atTop)
    simpa using this.add_const t
  -- `s k • u (φ k) → t • w`, and `H` is closed
  have hprod : Tendsto (fun k => s k • u (φ k)) atTop (𝓝 (t • w)) := hs_to_t.smul hlim
  exact hc.mem_of_tendsto hprod (Eventually.of_forall hstep)

/-! ### B. The maximal subspace, and the transverse part

Bourbaki quotients by the maximal subspace `V`.  In an inner product space one can instead
intersect with `Vᗮ`, and then everything stays inside `E`: no quotient norm, no open-map
argument for closedness of the image, and "the quotient contains no line" becomes the one-line
`V ⊓ Vᗮ = 0`.  `H = V ⊕ (H ⊓ Vᗮ)` is the structure theorem in this form. -/

/-- Directions along which `H` contains a whole line.  These form a subspace -- the largest one
contained in `H`. -/
def lineSpan (H : AddSubgroup E) : Submodule ℝ E where
  carrier := {u | ∀ t : ℝ, t • u ∈ H}
  add_mem' hu hv t := by simpa [smul_add] using H.add_mem (hu t) (hv t)
  zero_mem' t := by simpa using H.zero_mem
  smul_mem' c u hu t := by simpa [smul_smul] using hu (t * c)

@[simp] lemma mem_lineSpan {H : AddSubgroup E} {u : E} :
    u ∈ lineSpan H ↔ ∀ t : ℝ, t • u ∈ H := Iff.rfl

theorem lineSpan_le (H : AddSubgroup E) {u : E} (hu : u ∈ lineSpan H) : u ∈ H := by
  simpa using hu 1

/-- The part of `H` transverse to its lines. -/
noncomputable def transverse (H : AddSubgroup E) : AddSubgroup E :=
  H ⊓ (lineSpan H)ᗮ.toAddSubgroup

theorem transverse_le (H : AddSubgroup E) {x : E} (hx : x ∈ transverse H) : x ∈ H := hx.1

theorem isClosed_transverse {H : AddSubgroup E} (hc : IsClosed (H : Set E)) :
    IsClosed (transverse H : Set E) :=
  hc.inter (lineSpan H).isClosed_orthogonal

/-- **The structure theorem, in orthogonal form.**  Every element of `H` splits as a vector of
the maximal subspace plus a transverse one. -/
theorem mem_add {H : AddSubgroup E} {h : E} (hh : h ∈ H) :
    ∃ v ∈ lineSpan H, ∃ k ∈ transverse H, h = v + k := by
  have hcomp : CompleteSpace (lineSpan H) := FiniteDimensional.complete ℝ _
  set v := (lineSpan H).starProjection h with hv
  have hvV : v ∈ lineSpan H := (lineSpan H).starProjection_apply_mem h
  refine ⟨v, hvV, h - v, ⟨H.sub_mem hh (lineSpan_le H hvV), ?_⟩, by abel⟩
  simpa [hv] using (lineSpan H).sub_starProjection_mem_orthogonal h

/-- **B.**  The transverse part is uniformly separated: by construction it contains no line, so
`exists_line_of_small_elements` forbids arbitrarily small nonzero elements. -/
theorem exists_gap (H : AddSubgroup E) (hc : IsClosed (H : Set E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ transverse H, x ≠ 0 → ε ≤ ‖x‖ := by
  by_contra hcon
  push_neg at hcon
  -- no gap means arbitrarily small nonzero elements, so the transverse part contains a line
  obtain ⟨u, hu1, hline⟩ :=
    exists_line_of_small_elements (isClosed_transverse hc) (fun ε hε => by
      obtain ⟨x, hx, hx0, hxlt⟩ := hcon ε hε
      exact ⟨x, hx, hx0, hxlt⟩)
  -- but then `u` lies in the maximal subspace AND in its orthogonal complement
  have huV : u ∈ lineSpan H := fun t => transverse_le H (hline t)
  have huP : u ∈ (lineSpan H)ᗮ := by simpa using (hline 1).2
  have hbot : u ∈ (lineSpan H) ⊓ (lineSpan H)ᗮ := ⟨huV, huP⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hbot
  rw [(Submodule.mem_bot ℝ).1 hbot] at hu1
  simp at hu1

/-- **B, as Mathlib wants it.**  A uniform gap at `0` is discreteness of the subgroup. -/
theorem discreteTopology_transverse (H : AddSubgroup E) (hc : IsClosed (H : Set E)) :
    DiscreteTopology (transverse H) := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap H hc
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hpre : ((fun x : transverse H => (x : E)) ⁻¹' Metric.ball (0 : E) ε) = {0} := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      exact absurd hx (not_lt.2 (hgap x x.2 (fun h => hx0 (Subtype.ext h))))
    · rintro rfl; simpa using hε
  rw [← hpre]
  exact isOpen_induced Metric.isOpen_ball

/-- The same, for a `ℤ`-submodule: the form `ZLattice` consumes. -/
theorem discreteTopology_of_gap {L : Submodule ℤ E} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ x ∈ L, x ≠ 0 → ε ≤ ‖x‖) : DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hpre : ((fun x : L => (x : E)) ⁻¹' Metric.ball (0 : E) ε) = {0} := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      exact absurd hx (not_lt.2 (hgap x x.2 (fun h => hx0 (Subtype.ext h))))
    · rintro rfl; simpa using hε
  rw [← hpre]
  exact isOpen_induced Metric.isOpen_ball

/-! ### C–D. The transverse part is a lattice, and a lattice has a dual vector -/

theorem exists_dual_of_discrete (L : Submodule ℤ E) [DiscreteTopology L] (hne : L ≠ ⊥) :
    ∃ q : E, q ≠ 0 ∧ q ∈ Submodule.span ℝ (L : Set E) ∧
      ∀ k ∈ L, ∃ n : ℤ, ⟪q, k⟫ = (n : ℝ) := by
  classical
  set W := Submodule.span ℝ (L : Set E) with hW
  set f := W.subtype with hf
  set L₀ := L.comap (f.restrictScalars ℤ) with hL0
  have h_img : f '' L₀ = (L : Set E) := by
    rw [← LinearMap.coe_restrictScalars ℤ f, ← Submodule.map_coe (f.restrictScalars ℤ),
      Submodule.map_comap_eq_self]
    exact fun x hx ↦ LinearMap.mem_range.mpr ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  have hdisc : DiscreteTopology L₀ :=
    DiscreteTopology.preimage_of_continuous_injective (L : Set E)
      (LinearMap.continuous_of_finiteDimensional f) (injective_subtype _)
  have hlat : IsZLattice ℝ L₀ := ⟨by
    rw [← (Submodule.map_injective_of_injective (injective_subtype _)).eq_iff, Submodule.map_span,
      Submodule.map_top, range_subtype, h_img]⟩
  -- a Z-basis of L₀ is an R-basis of W
  let b0 := Module.Free.chooseBasis ℤ L₀
  let bR := b0.ofZLatticeBasis ℝ L₀
  -- the index type is nonempty, else W = ⊥ and L = ⊥
  have hnonempty : Nonempty (Module.Free.ChooseBasisIndex ℤ L₀) := by
    rw [← not_isEmpty_iff]
    intro hemp
    have hrank : Module.finrank ℝ W = 0 := by
      rw [Module.finrank_eq_card_basis bR]
      simp
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.1 hrank
    apply hne
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxW : x ∈ W := Submodule.subset_span hx
    rw [hW0] at hxW
    exact (Submodule.mem_bot ℝ).1 hxW
  obtain ⟨i0⟩ := hnonempty
  -- Riesz-represent the i0-th coordinate
  haveI : CompleteSpace ↥W := FiniteDimensional.complete ℝ _
  let φ : ↥W →ₗ[ℝ] ℝ := bR.coord i0
  let q0 : ↥W := (InnerProductSpace.toDual ℝ ↥W).symm (LinearMap.toContinuousLinearMap φ)
  have hq0 : ∀ x : ↥W, ⟪q0, x⟫ = φ x := fun x =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ↥W)
      (y := LinearMap.toContinuousLinearMap φ) (x := x)
  refine ⟨(q0 : E), ?_, q0.2, ?_⟩
  · -- q ≠ 0 because φ (b i0) = 1
    intro h0
    have : q0 = 0 := Subtype.ext h0
    have h1 : φ (bR i0) = 1 := by simp [φ]
    rw [← hq0 (bR i0), this] at h1
    simp at h1
  · intro k hk
    have hkW : k ∈ W := Submodule.subset_span hk
    have hkL0 : (⟨k, hkW⟩ : W) ∈ L₀ := by simpa [hL0, hf] using hk
    refine ⟨b0.repr ⟨⟨k, hkW⟩, hkL0⟩ i0, ?_⟩
    have hinner : ⟪(q0 : E), k⟫ = ⟪q0, (⟨k, hkW⟩ : W)⟫ := rfl
    rw [hinner, hq0]
    simpa [φ, Basis.coord] using
      (Module.Basis.ofZLatticeBasis_repr_apply ℝ L₀ b0 ⟨⟨k, hkW⟩, hkL0⟩ i0)


/-- **C + D.**  If `H` is a closed subgroup whose maximal subspace `V` is proper, there is a
nonzero `q` orthogonal to `V` with `⟪q, h⟫ ∈ ℤ` for every `h ∈ H`.

`exists_gap` makes `transverse H` discrete, so Mathlib's `ZLattice` API turns it into a lattice
of full rank in `Vᗮ` -- full rank because `H` spans `E` in the applications -- and `q` is the
first vector of the dual basis, transported into `Vᗮ` by Riesz. -/
theorem exists_dual {H : AddSubgroup E} (hc : IsClosed (H : Set E))
    (hspan : Submodule.span ℝ (H : Set E) = ⊤) (hproper : lineSpan H ≠ ⊤) :
    ∃ q : E, q ≠ 0 ∧ (∀ v ∈ lineSpan H, ⟪q, v⟫ = 0) ∧
      ∀ h ∈ H, ∃ n : ℤ, ⟪q, h⟫ = (n : ℝ) := by
  classical
  set L : Submodule ℤ E := AddSubgroup.toIntSubmodule (transverse H) with hL
  have hmemL : ∀ x : E, x ∈ L ↔ x ∈ transverse H := fun x => Iff.rfl
  -- discreteness, from the gap
  obtain ⟨ε, hε, hgap⟩ := exists_gap H hc
  haveI : DiscreteTopology L := discreteTopology_of_gap hε (fun x hx => hgap x ((hmemL x).1 hx))
  -- the transverse part is not trivial: otherwise `H` would sit inside its own maximal subspace
  have hne : L ≠ ⊥ := by
    intro h0
    apply hproper
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro x hx
    obtain ⟨v, hv, k, hk, rfl⟩ := mem_add hx
    have : k = 0 := (Submodule.mem_bot ℤ).1 (h0 ▸ (hmemL k).2 hk)
    simpa [this] using hv
  obtain ⟨q, hq0, hqspan, hqint⟩ := exists_dual_of_discrete L hne
  -- `q` lies in the span of the transverse part, hence orthogonal to the maximal subspace
  have hqperp : q ∈ (lineSpan H)ᗮ := by
    refine Submodule.span_le.2 (fun x hx => ((hmemL x).1 hx).2) hqspan
  refine ⟨q, hq0, fun v hv => ?_, fun h hh => ?_⟩
  · rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hqperp v hv
  · obtain ⟨v, hv, k, hk, rfl⟩ := mem_add hh
    obtain ⟨n, hn⟩ := hqint k ((hmemL k).2 hk)
    have hzero : ⟪q, v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hqperp v hv
    exact ⟨n, by rw [inner_add_right, hn, hzero, zero_add]⟩

/-! ### E. Kronecker -/

variable {n : ℕ}
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The subgroup `ℤⁿ + ℝ a`. -/
def lineGroup (a : Rn n) : AddSubgroup (Rn n) where
  carrier := {x | ∃ (m : Fin n → ℤ) (t : ℝ), ∀ i, x i = (m i : ℝ) + t * a i}
  add_mem' := by
    rintro x y ⟨m1, t1, h1⟩ ⟨m2, t2, h2⟩
    exact ⟨m1 + m2, t1 + t2, fun i => by simp [h1 i, h2 i]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨m, t, hm⟩
    exact ⟨-m, -t, fun i => by simp [hm i]; ring⟩

lemma mem_lineGroup {a x : Rn n} :
    x ∈ lineGroup a ↔ ∃ (m : Fin n → ℤ) (t : ℝ), ∀ i, x i = (m i : ℝ) + t * a i := Iff.rfl

lemma smul_mem_lineGroup (a : Rn n) (t : ℝ) : t • a ∈ lineGroup a :=
  ⟨0, t, fun i => by simp⟩

lemma single_mem_lineGroup (a : Rn n) (j : Fin n) :
    (EuclideanSpace.single j (1 : ℝ)) ∈ lineGroup a :=
  ⟨fun i => if i = j then 1 else 0, 0, fun i => by
    by_cases h : i = j <;> simp [PiLp.single_apply, h]⟩

lemma inner_single (q : Rn n) (j : Fin n) : ⟪q, EuclideanSpace.single j (1:ℝ)⟫ = q j := by
  simp [PiLp.inner_apply, PiLp.single_apply, Finset.sum_ite_eq']

lemma inner_eq_sum (q x : Rn n) : ⟪q, x⟫ = ∑ i, q i * x i := by
  simp [PiLp.inner_apply, mul_comm]


/-- **KRONECKER.**  If `a` satisfies no nontrivial integer linear relation then `ℤⁿ + ℝ a` is
dense in `ℝⁿ`. -/
theorem dense_lineGroup {n : ℕ} (a : Rn n)
    (h : ∀ q : Fin n → ℤ, (∑ i, (q i : ℝ) * a i) = 0 → q = 0) :
    Dense (lineGroup a : Set (Rn n)) := by
  classical
  set H := (lineGroup a).topologicalClosure with hH
  have hHc : IsClosed (H : Set (Rn n)) := (lineGroup a).isClosed_topologicalClosure
  have hsubH : ∀ {x}, x ∈ lineGroup a → x ∈ H := fun hx => (lineGroup a).le_topologicalClosure hx
  -- H spans, because it contains the standard basis
  have hspan : Submodule.span ℝ (H : Set (Rn n)) = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq]
    refine Submodule.span_le.2 ?_
    rintro x ⟨j, rfl⟩
    exact Submodule.subset_span (hsubH (by
      simpa using single_mem_lineGroup a j))
  -- `a` generates a line inside H
  have haV : a ∈ lineSpan H := fun t => hsubH (smul_mem_lineGroup a t)
  -- either the maximal subspace is everything -- and then H is everything -- or we get a relation
  by_cases htop : lineSpan H = ⊤
  · have : (H : Set (Rn n)) = Set.univ := by
      ext x
      refine ⟨fun _ => trivial, fun _ => lineSpan_le H (htop ▸ Submodule.mem_top)⟩
    rw [dense_iff_closure_eq, ← AddSubgroup.topologicalClosure_coe, ← hH, this]
  · exfalso
    obtain ⟨q, hq0, hqperp, hqint⟩ := exists_dual hHc hspan htop
    -- q is an integer vector
    choose Q hQ using fun j => hqint _ (hsubH (single_mem_lineGroup a j))
    have hqj : ∀ j, q j = (Q j : ℝ) := fun j => by rw [← inner_single q j, hQ j]
    -- and it annihilates a
    have hrel : (∑ i, (Q i : ℝ) * a i) = 0 := by
      have := hqperp a haV
      rw [inner_eq_sum] at this
      simpa [hqj] using this
    have : Q = 0 := h Q hrel
    exact hq0 (by ext j; simp [hqj, this])

/-- **Kronecker, transported to an arbitrary basis.**  If `b` is an `ℝ`-basis of `F` and the
coordinate vector `a` admits no nontrivial integer relation, then the `ℤ`-span of `b` plus the
line `ℝ·(∑ aᵢ bᵢ)` is dense in `F`.

This is the form L2 step (i) needs: `F` is the lattice subspace `W`, `b` a `ℤ`-basis of
`Λ = ℤᵈ ∩ W`, and `a` the coordinates of `v` in it. -/
theorem dense_of_basis {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (b : Basis (Fin k) ℝ F) (a : Rn k)
    (h : ∀ q : Fin k → ℤ, (∑ i, (q i : ℝ) * a i) = 0 → q = 0) :
    Dense {x : F | ∃ (m : Fin k → ℤ) (t : ℝ), x = ∑ i, ((m i : ℝ) + t * a i) • b i} := by
  classical
  -- the linear isomorphism carrying the standard coordinates to the basis `b`
  set e : Rn k ≃ₗ[ℝ] F := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).trans b.equivFun.symm with he
  set φ : Rn k ≃L[ℝ] F := e.toContinuousLinearEquiv with hφ
  have hφapp : ∀ x : Rn k, φ x = ∑ i, x i • b i := by
    intro x
    have : φ x = e x := rfl
    rw [this, he]
    simp [Basis.equivFun_symm_apply]
  -- the target set is exactly the image of the line group
  have himg : φ '' (lineGroup a : Set (Rn k)) =
      {x : F | ∃ (m : Fin k → ℤ) (t : ℝ), x = ∑ i, ((m i : ℝ) + t * a i) • b i} := by
    ext x
    constructor
    · rintro ⟨y, ⟨m, t, hy⟩, rfl⟩
      exact ⟨m, t, by rw [hφapp]; exact Finset.sum_congr rfl fun i _ => by rw [hy i]⟩
    · rintro ⟨m, t, rfl⟩
      refine ⟨WithLp.toLp 2 (fun i => (m i : ℝ) + t * a i), ⟨m, t, fun i => rfl⟩, ?_⟩
      rw [hφapp]
  rw [← himg]
  exact φ.surjective.denseRange.dense_image φ.continuous (dense_lineGroup a h)

/-- **Rank obstruction.**  Three `ℤ`-independent vectors spanning a discrete subgroup cannot all
lie in a subspace of dimension `< 3`.  This is what forbids `ℤ³` from injecting into a discrete
subgroup of a plane, and it is the engine of the `dim V(v) = 2` case. -/
theorem not_mem_of_rank_lt {F : Submodule ℝ E} (f : Fin 3 → E)
    (hf : LinearIndependent ℤ f) (hfF : ∀ i, f i ∈ F)
    (hdisc : DiscreteTopology (Submodule.span ℤ (Set.range f)))
    (hrank : Module.finrank ℝ F < 3) : False := by
  have hR : Set.finrank ℝ (Set.range f) ≤ Module.finrank ℝ F := by
    refine Submodule.finrank_mono ?_
    exact Submodule.span_le.2 (by rintro x ⟨i, rfl⟩; exact hfF i)
  have hZ : Set.finrank ℤ (Set.range f) = 3 := by
    rw [Set.finrank, finrank_span_eq_card hf]
    simp
  have heq := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [hZ] at heq
  omega

-- The trusted base.  No `sorryAx`.
#print axioms dense_lineGroup
#print axioms dense_of_basis

/-! ### Controls

A vacuous theorem compiles as readily as a true one, so: the hypothesis is satisfiable (else
`dense_lineGroup` says nothing) and it is restrictive (else it says nothing new). -/

-- (a) satisfiable: in dimension 1, `a = 1` admits no relation.
example : ∀ q : Fin 1 → ℤ, (∑ i, (q i : ℝ) * (EuclideanSpace.single 0 (1:ℝ)) i) = 0 → q = 0 := by
  intro q hq
  simp [PiLp.single_apply] at hq
  ext i
  fin_cases i
  simpa using hq

-- (b) restrictive: a rational direction has a relation, and indeed `ℤ² + ℝ(1,1)` is not dense --
--     it misses a neighbourhood of `(1/2, 0)`.  This is the rational case of the paper, the one
--     the certificate handles and Kronecker must not claim.
example : ¬ (∀ q : Fin 2 → ℤ,
    (∑ i, (q i : ℝ) *
      ((EuclideanSpace.single 0 (1:ℝ) + EuclideanSpace.single 1 (1:ℝ) : Rn 2) i)) = 0 →
      q = 0) := by
  intro hcon
  have := hcon ![1, -1] (by simp [PiLp.single_apply, Fin.sum_univ_two])
  have h0 := congrFun this 0
  simp at h0

end Horizon.Kronecker
