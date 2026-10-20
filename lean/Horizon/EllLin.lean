/-
  Linear algebra for the ellipsoid table (`Horizon.Ell6`): the map `B x = ½ (x₁+x₂, x₀+x₂, x₀+x₁)` sending
  `ℤ³` onto the face-centred cubic lattice, its inverse `T x = (−x₀+x₁+x₂, x₀−x₁+x₂, x₀+x₁−x₂)`, and the identity
  `‖B w‖² = wᵀ Q w` with `Q = ¼ [[2,1,1],[1,2,1],[1,1,2]]` that turns the balls `‖B (x − c)‖ < r` into the ellipsoids
  `(x − c)ᵀ Q (x − c) < r²`.
-/
import Horizon.Geometry

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- `B x = ½ (x₁ + x₂, x₀ + x₂, x₀ + x₁)`. -/
def Bmap (x : E) : E := WithLp.toLp 2 ![(x 1 + x 2) / 2, (x 0 + x 2) / 2, (x 0 + x 1) / 2]

/-- `T x = (−x₀ + x₁ + x₂, x₀ − x₁ + x₂, x₀ + x₁ − x₂)`, the inverse of `B`. -/
def Tmap (x : E) : E := WithLp.toLp 2 ![-x 0 + x 1 + x 2, x 0 - x 1 + x 2, x 0 + x 1 - x 2]

@[simp] lemma Bmap_apply0 (x : E) : Bmap x 0 = (x 1 + x 2) / 2 := rfl
@[simp] lemma Bmap_apply1 (x : E) : Bmap x 1 = (x 0 + x 2) / 2 := rfl
@[simp] lemma Bmap_apply2 (x : E) : Bmap x 2 = (x 0 + x 1) / 2 := rfl
@[simp] lemma Tmap_apply0 (x : E) : Tmap x 0 = -x 0 + x 1 + x 2 := rfl
@[simp] lemma Tmap_apply1 (x : E) : Tmap x 1 = x 0 - x 1 + x 2 := rfl
@[simp] lemma Tmap_apply2 (x : E) : Tmap x 2 = x 0 + x 1 - x 2 := rfl

lemma Bmap_add (x y : E) : Bmap (x + y) = Bmap x + Bmap y := by
  ext i; fin_cases i <;> simp <;> ring

lemma Bmap_sub (x y : E) : Bmap (x - y) = Bmap x - Bmap y := by
  ext i; fin_cases i <;> simp <;> ring

lemma Bmap_smul (t : ℝ) (x : E) : Bmap (t • x) = t • Bmap x := by
  ext i; fin_cases i <;> simp <;> ring

lemma Tmap_Bmap (x : E) : Tmap (Bmap x) = x := by
  ext i; fin_cases i <;> simp <;> ring

lemma Bmap_Tmap (x : E) : Bmap (Tmap x) = x := by
  ext i; fin_cases i <;> simp <;> ring

lemma Bmap_injective : Function.Injective Bmap := fun x y h => by
  rw [← Tmap_Bmap x, ← Tmap_Bmap y, h]

lemma Bmap_ne_zero {v : E} (hv : v ≠ 0) : Bmap v ≠ 0 := by
  intro h; apply hv; rw [← Tmap_Bmap v, h]; ext i; fin_cases i <;> simp

/-- **The quadratic form.** `‖B w‖² = ¼ (2w₀² + 2w₁² + 2w₂² + 2w₀w₁ + 2w₀w₂ + 2w₁w₂) = wᵀ Q w`. -/
lemma norm_Bmap_sq (w : E) :
    ‖Bmap w‖ ^ 2 = (2 * w 0 ^ 2 + 2 * w 1 ^ 2 + 2 * w 2 ^ 2
      + 2 * w 0 * w 1 + 2 * w 0 * w 2 + 2 * w 1 * w 2) / 4 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three]
  ring

end
end Horizon
