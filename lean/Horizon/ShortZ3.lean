/-
  The ℤ³ analogue of `line_meets_of_short_fcc`: the rational branch, outside the index set.

  `Reduction.line_meets_of_short_fcc` is hard-wired to the FCC family — it rounds to half-integer
  points and calls `fcc_centre` to turn the resulting lattice point into a configuration centre,
  and its numeric hypotheses are stated at `ρ = 707/2000`.  None of that transfers to an
  equal-radius configuration, which contains no ball of that radius at all.

  Over `ℤ³` the same argument is shorter.  Pick ANY ball `bl` of the configuration; its
  `ℤ³`-translates project to `π_p(ℤ³)` shifted by `π_p(D⁻¹ c)`.  Babai on a basis `(u,v)`
  completing `p` — determinant `±1` by Bezout, so no parity fix — puts every point of `p^⊥`
  within `½√(‖U‖² + ‖π_U V‖²)` of that lattice, and the hypothesis `hshort` says this is below
  `r`.  There is no `fcc_centre` step: the lattice point IS an integer translate.

  The bound is `< 4r²` rather than the FCC file's `16r²` because there is no halving: the FCC
  basis is `(U/2, V/2)`, which divides the Babai quantity by four.
-/
import Horizon.Reduction

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- **The rational branch over `ℤ³`.**  If `(p,u,v)` is a basis of `ℝ³` whose projected pair is
short in Babai's sense, then every line of direction `p` meets a translate of any single ball of
radius `rn/rd`. -/
theorem line_meets_of_short_Z3 {Dn : Int} (hD : 0 < Dn) {Bs : List Ball} {bl : Ball}
    (hbl : bl ∈ Bs) (hrn : 0 < bl.rn) (hrd : 0 < bl.rd)
    {p u v : V3} (hp0 : p ≠ ⟨0, 0, 0⟩) (hdet : det3 p u v ≠ 0)
    (hshort : ‖projP p.toE u.toE‖ ^ 2 + ‖projP (projP p.toE u.toE) (projP p.toE v.toE)‖ ^ 2
      < 4 * ((bl.rn : ℝ) / bl.rd) ^ 2) (q : E) :
    ∃ b ∈ Config Dn Bs, ∃ t : ℝ, dist (q + t • p.toE) b.1 < b.2 := by
  have hpE : p.toE ≠ 0 := fun h => hp0 (toE_eq_zero h)
  have hp : ⟪p.toE, p.toE⟫ ≠ 0 := fun h => hpE (inner_self_eq_zero.1 h)
  have hdne : dete p.toE u.toE v.toE ≠ 0 := by rw [dete_toE]; exact_mod_cast hdet
  set U : E := projP p.toE u.toE with hUdef
  set V : E := projP p.toE v.toE with hVdef
  -- round the projection of q RELATIVE to the chosen centre; the ball supplies the offset
  set c : E := (Dn : ℝ)⁻¹ • bl.c.toE with hcdef
  set y : E := projP p.toE (q - c) with hydef
  set A : ℝ := dete p.toE (q - c) v.toE / dete p.toE u.toE v.toE with hA
  set B : ℝ := dete p.toE u.toE (q - c) / dete p.toE u.toE v.toE with hB
  have hycoord : y = A • U + B • V := by rw [hydef, projP_mem_span hdne hp (q - c)]; rfl
  obtain ⟨k, m, hkm⟩ := exists_round_near U V hycoord
  have hlt : ‖y - ((k : ℝ) • U + (m : ℝ) • V)‖ < (bl.rn : ℝ) / bl.rd := by
    have hsq : ‖y - ((k : ℝ) • U + (m : ℝ) • V)‖ ^ 2 < ((bl.rn : ℝ) / bl.rd) ^ 2 := by
      nlinarith [hkm, hshort]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  -- the lattice point is an honest integer translate: no `fcc_centre` needed
  set w : V3 := V3.add (V3.zsmul k u) (V3.zsmul m v) with hw
  refine ⟨((Dn : ℝ)⁻¹ • bl.c.toE + w.toE, (bl.rn : ℝ) / bl.rd), ⟨bl, hbl, w, rfl⟩, ?_⟩
  refine (line_meets_ball_iff hp q _ _).2 ?_
  have hwE : w.toE = (k : ℝ) • u.toE + (m : ℝ) • v.toE := by
    simp only [hw, toE_add, toE_zsmul]
  have hcentre : projP p.toE ((Dn : ℝ)⁻¹ • bl.c.toE + w.toE)
      = projP p.toE c + ((k : ℝ) • U + (m : ℝ) • V) := by
    rw [projP_add, hwE]
    simp only [projP_add, projP_smul, hcdef, hUdef, hVdef]
  rw [projP_sub, hcentre]
  have : projP p.toE q - (projP p.toE c + ((k : ℝ) • U + (m : ℝ) • V))
      = y - ((k : ℝ) • U + (m : ℝ) • V) := by
    rw [hydef, projP_sub]; module
  rw [this]
  exact hlt

end

end Horizon
