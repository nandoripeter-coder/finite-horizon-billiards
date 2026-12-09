/-
  Layer 2 for a general lattice, part 1: the lattice `Λ = B ℤ³ ⊂ E` given by three column vectors
  `b₁, b₂, b₃` whose Gram matrix is `G = Gi / sG`, the embedding `e : ℤ³ → Λ`, and the Gram bridge.

  `B` is irrational in general (only `G` is rational), so it is never a concrete definition: every
  statement quantifies over ANY `b₁, b₂, b₃` with the right inner products (`LatBasis`).  The checker's
  integers are recovered exactly as in `Gram.lean`, with `dot` replaced by `dotG / sG`:

      (dotG p p · sG) · ‖x·π_{e p}(e u) + y·π_{e p}(e v)‖²  =  qform (gramG Gi p u v) x y.
-/
import Horizon.Gram
import Horizon.CheckG

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- Three vectors of `E` with Gram matrix `Gi / sG`. -/
structure LatBasis (G : Sym3) (sG : Int) where
  b1 : E
  b2 : E
  b3 : E
  h11 : ⟪b1, b1⟫ = (G.a11 : ℝ) / sG
  h12 : ⟪b1, b2⟫ = (G.a12 : ℝ) / sG
  h13 : ⟪b1, b3⟫ = (G.a13 : ℝ) / sG
  h22 : ⟪b2, b2⟫ = (G.a22 : ℝ) / sG
  h23 : ⟪b2, b3⟫ = (G.a23 : ℝ) / sG
  h33 : ⟪b3, b3⟫ = (G.a33 : ℝ) / sG

variable {G : Sym3} {sG : Int}

/-- The lattice point with integer coordinates `a`. -/
def LatBasis.e (L : LatBasis G sG) (a : V3) : E :=
  (a.x : ℝ) • L.b1 + (a.y : ℝ) • L.b2 + (a.z : ℝ) • L.b3

/-- The point with REAL coordinates `w` (for centres `D⁻¹ c` and for transporting lines). -/
def LatBasis.ofE (L : LatBasis G sG) (w : E) : E := w 0 • L.b1 + w 1 • L.b2 + w 2 • L.b3

lemma LatBasis.ofE_toE (L : LatBasis G sG) (a : V3) : L.ofE a.toE = L.e a := by
  simp [LatBasis.ofE, LatBasis.e, V3.toE]

/-- `⟪e a, e b⟫ = aᵀ G b`. -/
lemma LatBasis.inner_e (L : LatBasis G sG) (a b : V3) :
    ⟪L.e a, L.e b⟫ = ((dotG G a b : Int) : ℝ) / sG := by
  simp only [LatBasis.e, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    L.h11, L.h12, L.h13, L.h22, L.h23, L.h33, real_inner_comm L.b1 L.b2, real_inner_comm L.b1 L.b3,
    real_inner_comm L.b2 L.b3, dotG]
  push_cast
  ring

/-- **The Gram bridge** in the `G` metric. -/
theorem LatBasis.gram_bridgeG (L : LatBasis G sG) (hsG : 0 < sG) (p u v : V3) (hp : dotG G p p ≠ 0)
    (x y : ℝ) :
    ((dotG G p p * sG : Int) : ℝ) * ‖x • projP (L.e p) (L.e u) + y • projP (L.e p) (L.e v)‖ ^ 2
      = ((gramG G p u v).1 : ℝ) * x ^ 2
        + 2 * ((gramG G p u v).2.1 : ℝ) * x * y
        + ((gramG G p u v).2.2 : ℝ) * y ^ 2 := by
  have hs0 : (sG : ℝ) ≠ 0 := by exact_mod_cast hsG.ne'
  have hp0 : ((dotG G p p : Int) : ℝ) ≠ 0 := by exact_mod_cast hp
  have hp' : ⟪L.e p, L.e p⟫ ≠ 0 := by rw [L.inner_e]; exact div_ne_zero hp0 hs0
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_projP _ _ _ hp', L.inner_e, real_inner_comm (L.e v) (L.e u), gramG]
  have hsym : dotG G v u = dotG G u v := by simp only [dotG]; ring
  have hsym2 : dotG G p u = dotG G u p := by simp only [dotG]; ring
  have hsym3 : dotG G p v = dotG G v p := by simp only [dotG]; ring
  rw [hsym]
  field_simp
  push_cast
  ring

end
end Horizon
