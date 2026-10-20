/-
  Lemma G: from the integer facts to the real bound.

  `LemmaG.lean` proves the two integer facts the plan factors Lemma G into.  This file carries
  them across to `ℝ`, which is the shape the trichotomy consumes.

  The bridge is the same one layer 2 uses (`Gram.lean`'s `gram_bridge`): a squared length in
  `p^⊥` equals an integer quadratic form divided by `pp`.  Here the form is diagonal, because
  `n` and `w = p × n` are orthogonal --- that is exactly what `cross_sq` and `n_perp_cross` buy,
  and it is why the two displacements in Lemma G's proof combine by Pythagoras rather than by a
  triangle inequality.
-/
import Horizon.LemmaG
import Horizon.Gram

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- `n` and `p × n` are orthogonal as real vectors. -/
theorem inner_n_cross (p n : V3) : ⟪n.toE, (crossP p n).toE⟫ = 0 := by
  rw [inner_toE]
  exact_mod_cast congrArg (fun z : Int => (z : ℝ)) (n_perp_cross p n)

/-- `|p × n|² = pp · nn` over `ℝ`, when `n ⊥ p`. -/
theorem norm_cross_sq (p n : V3) (h : dot p n = 0) :
    ‖(crossP p n).toE‖ ^ 2 = ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toE]
  exact_mod_cast congrArg (fun z : Int => (z : ℝ)) (cross_sq p n h)

/-- **Pythagoras in `p^⊥`.**  Any displacement written in the orthogonal pair `(n, p × n)` has
squared length the sum of the two squared components.  This is the step Lemma G's proof needs:
"reaching a nearest line" moves along `n`, "moving along it" moves along `p × n`, and the two
are perpendicular, so the costs add in squares. -/
theorem split_norm_sq (p n : V3) (a b : ℝ) :
    ‖a • n.toE + b • (crossP p n).toE‖ ^ 2
      = a ^ 2 * ‖n.toE‖ ^ 2 + b ^ 2 * ‖(crossP p n).toE‖ ^ 2 := by
  have h1 : ⟪n.toE, (crossP p n).toE⟫ = 0 := inner_n_cross p n
  have h2 : ⟪(crossP p n).toE, n.toE⟫ = 0 := by rw [real_inner_comm]; exact h1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2]
  ring

end

end Horizon
