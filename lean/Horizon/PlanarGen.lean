/-
  The planar branch, generalised over the denominator.

  `Reduction.line_meets_of_planar_of_cover` is generic in the ball list but hard-wired to the
  global `D = 12`: correct for the 19- and 27-ball unequal configurations, which share that
  denominator, and unusable for an equal-radius configuration at `D = 300`.

  The proof uses `D` in exactly two places -- forming the centre `z` and naming `Config D B` --
  and nothing else in it depends on the value.  So rather than thread `{Dn : Int}` through the
  twenty `D`-dependent declarations of the file that carries `finite_horizon`, it is duplicated
  here with the parameter added.  The body is otherwise unchanged, deliberately: any divergence
  between the two would be a place for the equal-radius argument to differ from the proved one
  without anyone noticing.
-/
import Horizon.Reduction

namespace Horizon

noncomputable section
open Kronecker Submodule Module
open scoped RealInnerProductSpace

theorem line_meets_of_planar_of_cover_gen {Dn : Int} {B : List Ball} {v : E} (hv : v ≠ 0)
    (hirr : ¬ ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ v = c • p.toE)
    {n : V3} (hn : n.toE ≠ 0) (hperp : ⟪n.toE, v⟫ = 0)
    (hcov : ∀ s : ℝ, ∃ bl ∈ B, ∃ N₀ : V3,
        |s - ⟪(Dn : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((bl.rn : ℝ) / bl.rd) * ‖n.toE‖)
    (q : E) :
    ∃ b ∈ Config Dn B, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  have hvv : ⟪v, v⟫ ≠ 0 := fun h => hv (inner_self_eq_zero.1 h)
  have hV := lineSpan_hull_eq hv hirr hn hperp
  obtain ⟨bl, hbl, N₀, hN₀⟩ := hcov ⟪q, n.toE⟫
  set z : E := (Dn : ℝ)⁻¹ • bl.c.toE + N₀.toE with hz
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
end

end Horizon
