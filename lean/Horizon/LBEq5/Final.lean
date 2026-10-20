/-
  LBEq5, layer 4: the statement in Euclidean form.

  Four open balls of a common radius `r` in ℝ³, with all their ℤ³-translates pairwise disjoint
  (`2r ≤ dist (c i) (c j + n)` for i ≠ j), always leave a line of ℝ³ that meets none of the balls
  `B(c i + n, r)` (it stays at distance ≥ r from every centre).  The certificate enters only
  through `hroot : Good root`, discharged in `Main.lean`.
-/
import Horizon.LBEq5.Reduce
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Horizon.LBEq5

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- an integer vector as a point of ℝ³ -/
def zE (n : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun k => (n k : ℝ))

lemma dist_sq_nsq (x y : E3) : dist x y ^ 2 = nsq (fun k => x.ofLp k - y.ofLp k) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [nsq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

theorem four_equal_free_E (hroot : Good root) (c : Fin 4 → E3) (r : ℝ) (hr : 0 ≤ r)
    (hdisj : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, 2 * r ≤ dist (c i) (c j + zE n)) :
    ∃ q v : E3, v ≠ 0 ∧ ∀ (i : Fin 4) (n : Fin 3 → ℤ) (t : ℝ), r ≤ dist (q + t • v) (c i + zE n) := by
  let c' : Fin 4 → R3 := fun i => (c i).ofLp
  have hd : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, 4 * r ^ 2 ≤ nsq (c' i - c' j + zv n) := by
    intro i j hij n
    have h := hdisj i j hij (-n)
    have h2 : (2 * r) ^ 2 ≤ dist (c i) (c j + zE (-n)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [dist_sq_nsq] at h2
    have e : (fun k => (c i).ofLp k - (c j + zE (-n)).ofLp k) = c' i - c' j + zv n := by
      funext k; simp [c', zE, zv]; ring
    rw [e] at h2; nlinarith
  obtain ⟨q, v, hv, hfree⟩ := four_equal_free hroot c' r hd
  refine ⟨WithLp.toLp 2 q, WithLp.toLp 2 v, ?_, ?_⟩
  · intro h; apply hv
    have := congrArg WithLp.ofLp h
    simpa using this
  intro i n t
  have h := hfree i n t
  have e : (fun k => (WithLp.toLp 2 q + t • WithLp.toLp 2 v : E3).ofLp k - (c i + zE n).ofLp k) =
      q + t • v - (c' i + zv n) := by
    funext k; simp [c', zE, zv]
  have hd2 : r ^ 2 ≤ dist (WithLp.toLp 2 q + t • WithLp.toLp 2 v) (c i + zE n) ^ 2 := by
    rw [dist_sq_nsq, e]; exact h
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg hd2 |>.trans' le_rfl

end

end Horizon.LBEq5
