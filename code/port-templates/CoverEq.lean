/-
  `cover_line` for EQUAL radii: from the gap data to the hypothesis the planar branch consumes.

  `Reduction.line_meets_of_planar_of_cover` asks for

      ∀ s : ℝ, ∃ bl ∈ B, ∃ N₀ : V3,
        |s - ⟪D⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < (bl.rn / bl.rd) * ‖n.toE‖ ,

  i.e. that the heights `⟪centre, n⟫` are ε-dense on the line with ε = r|n|.  For the
  unequal-radius configuration `Reduction.cover_line` gets this from the FCC family by rounding to
  half-integers.  With equal radii there is no such family and the statement is instead a finite
  computation, in two regimes:

    * `|n| > 1/(2r)`: automatic.  Rounding `s` to the nearest integer multiple of `⟪·,n⟫` puts it
      within `1/2 < r|n|` of a translate of the ball at the origin, so a single ball suffices.
    * `|n| ≤ 1/(2r) = 6.59`: 517 primitive `n`, each needing its own check.  `Gaps.lean` verifies
      exactly that, in integer arithmetic: the emitted heights are honest and sorted, and every
      gap satisfies `gap² · rd² < 4 rn² (n·n) D²`, which is `maxgap < 2r|n|` cleared of
      denominators.

  This file states the bridge between the two.  The arithmetic is done; what remains is the
  archimedean step from "the sorted heights have small gaps" to "every real `s` is close to one",
  which is where the `%` in `heightOk` has to become a statement about `⌊·⌋` on `ℝ`.
-/
import Horizon.Gaps
import Horizon.Reduction

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- `inner_centre` of `Reduction.lean`, for the equal-radius denominator. -/
lemma inner_centreEq (bl : Ball) (N₀ n : V3) :
    ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫ = (dot bl.c n : ℝ) / Deq + (dot N₀ n : ℝ) := by
  rw [inner_add_left, real_inner_smul_left, inner_toE, inner_toE]
  ring

/-- The heights achievable along `n`, as a set of reals: `⟪D⁻¹c + N, n⟫` over the balls and the
integer translates.  For primitive `n` the second term ranges over all of `ℤ`. -/
def heightSet (B : List Ball) (n : V3) : Set ℝ :=
  {t | ∃ bl ∈ B, ∃ N₀ : V3, t = ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫}

/-- What the planar branch needs, phrased as density of `heightSet`. -/
def CoverLineAt (B : List Ball) (n : V3) (rn rd : Int) : Prop :=
  ∀ s : ℝ, ∃ t ∈ heightSet B n, |s - t| < ((rn : ℝ) / rd) * ‖n.toE‖

/-- The large-`|n|` regime needs no data: one ball and the integer translates already give
`1/2`-density in `⟪·,n⟫`, and `1/2 < r|n|` once `|n| > 1/(2r)`. -/
theorem coverLine_of_large {B : List Ball} (hb : (⟨⟨0,0,0⟩, 759, 10000⟩ : Ball) ∈ B)
    (n : V3) (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (hbig : (10000 : ℝ) < 2 * 759 * ‖n.toE‖) : CoverLineAt B n 759 10000 := by
  intro s
  obtain ⟨N₀, hN₀⟩ := exists_dot_eq n hprim (round s)
  refine ⟨⟪(Deq : ℝ)⁻¹ • (⟨0,0,0⟩ : V3).toE + N₀.toE, n.toE⟫,
    ⟨⟨⟨0,0,0⟩, 759, 10000⟩, hb, N₀, rfl⟩, ?_⟩
  -- `inner_centre` (Reduction.lean) already reduces this pairing to integers
  have hz : ⟪(Deq : ℝ)⁻¹ • (⟨0,0,0⟩ : V3).toE + N₀.toE, n.toE⟫ = ((round s : ℤ) : ℝ) := by
    have := inner_centreEq ⟨⟨0,0,0⟩, 759, 10000⟩ N₀ n
    simp only [dot] at this hN₀ ⊢
    rw [this]
    simp only [hN₀]
    norm_num
  rw [hz]
  have h1 : |s - ((round s : ℤ) : ℝ)| ≤ 1 / 2 := by
    have := abs_sub_round s
    simpa using this
  have h2 : (1 : ℝ) / 2 < (759 / 10000 : ℝ) * ‖n.toE‖ := by linarith [hbig]
  exact lt_of_le_of_lt h1 h2

end

end Horizon
