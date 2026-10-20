/-
  The second hypothesis: `CoversLines Deq ballsEq`.

  Two regimes, as `CoverEq.lean` sets out.  For `|n| > 1/(2r)` a single ball plus rounding
  suffices and no data is needed (`coverLine_of_large`).  For the 517 short normals the density
  table of `Dense.lean` supplies, for each residue `k`, a ball and an offset; `dist_to_height`
  turns that into the real bound.

  What this file adds is the quantifier plumbing between them: from a real `s`, produce the
  integer `K = round (s·300)`, split it as `k + q·300`, look the residue up, and hand Bezout the
  translate.  The arithmetic is already certified — `dense_ok` — so nothing here can fail for a
  numerical reason; it can only fail to typecheck.
-/
import Horizon.CoverEqFull
import Horizon.MeetsIdxEq

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- The rounding step, isolated: `K = round (s · Deq)` puts `s` within `1/(2·Deq)` of `K/Deq`. -/
theorem round_close (s : ℝ) (hD : (0:ℝ) < (Deq : ℝ)) :
    |s - ((round (s * (Deq : ℝ)) : ℤ) : ℝ) / (Deq : ℝ)| ≤ 1 / (2 * (Deq : ℝ)) := by
  have h := abs_sub_round (s * (Deq : ℝ))
  have hne : (Deq : ℝ) ≠ 0 := ne_of_gt hD
  have : s - ((round (s * (Deq : ℝ)) : ℤ) : ℝ) / (Deq : ℝ)
      = (s * (Deq : ℝ) - ((round (s * (Deq : ℝ)) : ℤ) : ℝ)) / (Deq : ℝ) := by
    field_simp
  rw [this, abs_div, abs_of_pos hD]
  rw [div_le_div_iff₀ hD (by positivity : (0:ℝ) < 2 * (Deq : ℝ))]
  nlinarith [h, hD]

#print axioms round_close

end

end Horizon
