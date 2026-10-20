/-
  Kronecker in lattice coordinates, in any dimension.

  For a closed subgroup `H` of a finite-dimensional real inner product space whose maximal subspace
  is `V = lineSpan H`, `Kronecker.exists_dual` produces ONE vector `q ⊥ V` with `⟪q, H⟫ ⊆ ℤ`.  Here
  we take the whole dual basis of the transverse lattice instead, and get `dim (span transverse)`
  linearly independent such vectors (`exists_dual_family`).  Applied to `H = closure (ℤⁿ + ℝv)`:
  every such `q` is an INTEGER vector orthogonal to `v`, so

      if fewer than `k` independent integer vectors are orthogonal to `v`, then `dim Vᗮ < k`,

  i.e. the line `ℝv` is dense, modulo `ℤⁿ`, in a subspace of codimension at most the rank of the
  integer vectors orthogonal to it.  This is the statement that the d = 3 development avoided
  (`Reduction.lean` uses only `dim ≥ 2` in ℝ³); in d = 4 it is what the hyperplane and plane cases
  of the reduction stand on.
-/

import Horizon.Kronecker

namespace Horizon.Hull

open Kronecker Submodule Module
open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The dual family of a lattice.**  A discrete `ℤ`-submodule `L` has `dim (span L)` linearly
independent vectors in its span, each pairing integrally with `L`. -/
theorem exists_dual_family_of_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ (ι : Type u) (_ : Fintype ι) (q : ι → E), LinearIndependent ℝ q ∧
      Fintype.card ι = Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ∧
      (∀ i, q i ∈ Submodule.span ℝ (L : Set E)) ∧
      ∀ i, ∀ k ∈ L, ∃ n : ℤ, ⟪q i, k⟫ = (n : ℝ) := by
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
  let b0 := Module.Free.chooseBasis ℤ L₀
  let bR := b0.ofZLatticeBasis ℝ L₀
  haveI : CompleteSpace ↥W := FiniteDimensional.complete ℝ _
  -- Riesz-represent every coordinate
  let qW : Module.Free.ChooseBasisIndex ℤ L₀ → ↥W := fun i =>
    (InnerProductSpace.toDual ℝ ↥W).symm (LinearMap.toContinuousLinearMap (bR.coord i))
  have hqW : ∀ i (x : ↥W), ⟪qW i, x⟫ = bR.coord i x := fun i x =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ↥W)
      (y := LinearMap.toContinuousLinearMap (bR.coord i)) (x := x)
  refine ⟨Module.Free.ChooseBasisIndex ℤ L₀, inferInstance, fun i => (qW i : E), ?_, ?_, ?_, ?_⟩
  · -- ⟪q i, b j⟫ = δ i j
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun x : E => ⟪x, (bR i : E)⟫) hg
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at this
    have hδ : ∀ j, ⟪(qW j : E), (bR i : E)⟫ = if j = i then 1 else 0 := by
      intro j
      have : ⟪(qW j : E), (bR i : E)⟫ = ⟪qW j, bR i⟫ := rfl
      rw [this, hqW]
      simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
    simpa [hδ] using this
  · rw [Module.finrank_eq_card_basis bR]
  · exact fun i => (qW i).2
  · intro i k hk
    have hkW : k ∈ W := Submodule.subset_span hk
    have hkL0 : (⟨k, hkW⟩ : W) ∈ L₀ := by simpa [hL0, hf] using hk
    refine ⟨b0.repr ⟨⟨k, hkW⟩, hkL0⟩ i, ?_⟩
    have hinner : ⟪(qW i : E), k⟫ = ⟪qW i, (⟨k, hkW⟩ : W)⟫ := rfl
    rw [hinner, hqW]
    simpa [Basis.coord] using
      (Module.Basis.ofZLatticeBasis_repr_apply ℝ L₀ b0 ⟨⟨k, hkW⟩, hkL0⟩ i)

/-- The transverse part of a spanning closed subgroup spans the orthogonal complement of its
maximal subspace. -/
theorem span_transverse {H : AddSubgroup E} (hspan : Submodule.span ℝ (H : Set E) = ⊤) :
    Submodule.span ℝ ((transverse H : AddSubgroup E) : Set E) = (lineSpan H)ᗮ := by
  apply le_antisymm
  · rw [Submodule.span_le]; exact fun x hx => hx.2
  · intro y hy
    -- y is a combination of elements of H; each splits as (element of V) + (transverse element)
    have hyH : y ∈ Submodule.span ℝ (H : Set E) := by rw [hspan]; trivial
    have key : Submodule.span ℝ (H : Set E) ≤
        lineSpan H ⊔ Submodule.span ℝ ((transverse H : AddSubgroup E) : Set E) := by
      rw [Submodule.span_le]
      intro h hh
      obtain ⟨v, hv, k, hk, rfl⟩ := mem_add hh
      exact Submodule.add_mem_sup hv (Submodule.subset_span hk)
    obtain ⟨v, hv, k, hk, hvk⟩ := Submodule.mem_sup.1 (key hyH)
    -- y ⊥ V and k ⊥ V, so v = y − k ⊥ V and v ∈ V: v = 0
    have hkperp : k ∈ (lineSpan H)ᗮ := by
      have : Submodule.span ℝ ((transverse H : AddSubgroup E) : Set E) ≤ (lineSpan H)ᗮ := by
        rw [Submodule.span_le]; exact fun x hx => hx.2
      exact this hk
    have hvperp : v ∈ (lineSpan H)ᗮ := by
      have : v = y - k := by rw [← hvk]; abel
      rw [this]; exact Submodule.sub_mem _ hy hkperp
    have hv0 : v = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 hvperp v hv
      exact inner_self_eq_zero.1 (by rw [real_inner_comm]; exact this)
    rw [← hvk, hv0, zero_add]; exact hk

/-- **The dual family of a closed subgroup.**  If `H` is closed and spans, there are
`dim (lineSpan H)ᗮ` linearly independent vectors orthogonal to `lineSpan H`, each pairing
integrally with every element of `H`. -/
theorem exists_dual_family {H : AddSubgroup E} (hc : IsClosed (H : Set E))
    (hspan : Submodule.span ℝ (H : Set E) = ⊤) :
    ∃ (ι : Type u) (_ : Fintype ι) (q : ι → E), LinearIndependent ℝ q ∧
      Fintype.card ι = Module.finrank ℝ (lineSpan H)ᗮ ∧
      (∀ i, ∀ v ∈ lineSpan H, ⟪q i, v⟫ = 0) ∧
      ∀ i, ∀ h ∈ H, ∃ n : ℤ, ⟪q i, h⟫ = (n : ℝ) := by
  classical
  set L : Submodule ℤ E := AddSubgroup.toIntSubmodule (transverse H) with hL
  have hmemL : ∀ x : E, x ∈ L ↔ x ∈ transverse H := fun x => Iff.rfl
  obtain ⟨ε, hε, hgap⟩ := exists_gap H hc
  haveI : DiscreteTopology L := discreteTopology_of_gap hε (fun x hx => hgap x ((hmemL x).1 hx))
  obtain ⟨ι, hι, q, hind, hcard, hqspan, hqint⟩ := exists_dual_family_of_discrete L
  have hspanL : Submodule.span ℝ (L : Set E) = (lineSpan H)ᗮ := span_transverse hspan
  refine ⟨ι, hι, q, hind, by rw [hcard, hspanL], fun i v hv => ?_, fun i h hh => ?_⟩
  · have hqi : q i ∈ (lineSpan H)ᗮ := hspanL ▸ hqspan i
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hqi v hv
  · obtain ⟨v, hv, k, hk, rfl⟩ := mem_add hh
    obtain ⟨n, hn⟩ := hqint i k ((hmemL k).2 hk)
    have hqi : q i ∈ (lineSpan H)ᗮ := hspanL ▸ hqspan i
    have hzero : ⟪q i, v⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hqi v hv
    exact ⟨n, by rw [inner_add_right, hn, hzero, zero_add]⟩

end Horizon.Hull
