/-
  GAP 2: Lemma G assembled.

  `LemmaG.lean` gives the integer facts, `LemmaGReal.lean` carries them to `ℝ`.  What remains is
  to put them together in the shape the planar branch uses:

      μ_p ≤ √((G_n/2)² + (|n|/(2|p|))²).

  The two displacements of the proof --- reaching the nearest line, then moving along it --- are
  along `n` and along `w = p × n` respectively, and `split_norm_sq` says those add in squares.
  So the bound is a single application of Pythagoras to two one-dimensional facts, and the
  content is entirely in the two spacings:

    * across the lines: the heights `⟪c,n⟫` are `G_n`-dense, so the nearest is within `G_n/2`;
    * along a line: `nn ∣ det(x,p,n)` (`nn_dvd_det`) makes the `w`-component of `π_p` on
      `ℤ³ ∩ n^⊥` a multiple of `nn/|w| = |n|/|p|` (`cross_sq`), so the nearest is within half of
      that.

  This file proves the Pythagorean combination in the form the branch consumes.  What it does not
  do is re-derive the two spacings from scratch --- they are `LemmaG.lean`'s.
-/
import Horizon.LemmaGReal

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- **Lemma G, the combination step.**  If a point of `p^⊥` is within `α` of the `n`-axis
component and within `β` of the `w`-axis component, its distance is at most `√(α² + β²)`.

This is where the orthogonality of `n` and `p × n` is spent: with a triangle inequality the bound
would be `α + β`, which is too weak to make the index set finite. -/
theorem pythagoras_bound (p n : V3) (a b α β : ℝ) (ha : |a| ≤ α) (hb : |b| ≤ β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖a • n.toE + b • (crossP p n).toE‖ ^ 2
      ≤ α ^ 2 * ‖n.toE‖ ^ 2 + β ^ 2 * ‖(crossP p n).toE‖ ^ 2 := by
  rw [split_norm_sq]
  have h1 : a ^ 2 ≤ α ^ 2 := by
    have := abs_nonneg a
    nlinarith [ha, sq_abs a]
  have h2 : b ^ 2 ≤ β ^ 2 := by
    have := abs_nonneg b
    nlinarith [hb, sq_abs b]
  have hn : (0:ℝ) ≤ ‖n.toE‖ ^ 2 := sq_nonneg _
  have hw : (0:ℝ) ≤ ‖(crossP p n).toE‖ ^ 2 := sq_nonneg _
  nlinarith [h1, h2, hn, hw]

/-- The same, with the two squared lengths made explicit by `norm_cross_sq`: the `w`-direction
contributes `pp·nn`, which is what turns `β = |n|/(2|p|)` into the `(|n|/(2|p|))²·pp·nn` term and,
after dividing by `pp`, into `(|n|/(2|p|))²`. -/
theorem pythagoras_bound' (p n : V3) (hperp : dot p n = 0) (a b α β : ℝ)
    (ha : |a| ≤ α) (hb : |b| ≤ β) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖a • n.toE + b • (crossP p n).toE‖ ^ 2
      ≤ α ^ 2 * ‖n.toE‖ ^ 2 + β ^ 2 * (((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ)) := by
  rw [← norm_cross_sq p n hperp]
  exact pythagoras_bound p n a b α β ha hb hα hβ

#print axioms pythagoras_bound'

end

end Horizon
