/-
  LB4, layer 4: the statement in Euclidean form.  Three open balls of any radii in ℝ³, with all
  ℤ³-translates of balls of positive radius pairwise disjoint, always leave a line of ℝ³ meeting
  none of them.  The certificate enters through `hroot : Good root` (see `Main.lean`).
-/
import Horizon.LB4.Reduce
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Horizon.LB4

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def zE (n : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun k => (n k : ℝ))

lemma dist_sq_nsq (x y : E3) : dist x y ^ 2 = nsq (fun k => x.ofLp k - y.ofLp k) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [nsq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

theorem three_free_E (hroot : Good root) (c : Fin 3 → E3) (ρ : Fin 3 → ℝ) (hpos : ∀ i, 0 ≤ ρ i)
    (hdisj : ∀ (i j : Fin 3) (n : Fin 3 → ℤ), (i ≠ j ∨ n ≠ 0) → 0 < ρ i → 0 < ρ j →
      ρ i + ρ j ≤ dist (c i) (c j + zE n)) :
    ∃ q v : E3, v ≠ 0 ∧ ∀ (i : Fin 3) (n : Fin 3 → ℤ) (t : ℝ), ρ i ≤ dist (q + t • v) (c i + zE n) := by
  let c' : Fin 3 → R3 := fun i => (c i).ofLp
  have hhalf : ∀ i, ρ i ≤ 1 / 2 := by
    intro i
    rcases (hpos i).lt_or_eq with h | h
    · have := hdisj i i ![1, 0, 0] (Or.inr (by intro h'; have := congrFun h' 0; simp at this)) h h
      have e : dist (c i) (c i + zE ![1, 0, 0]) = 1 := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
        simp [zE, Fin.sum_univ_three]
      linarith
    · rw [← h]; norm_num
  have hd : ∀ i j : Fin 3, i ≠ j → 0 < ρ i → 0 < ρ j → ∀ n : Fin 3 → ℤ,
      (ρ i + ρ j) ^ 2 ≤ nsq (c' i - c' j + zv n) := by
    intro i j hij hi hj n
    have h := hdisj i j (-n) (Or.inl hij) hi hj
    have h2 : (ρ i + ρ j) ^ 2 ≤ dist (c i) (c j + zE (-n)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [dist_sq_nsq] at h2
    have e : (fun k => (c i).ofLp k - (c j + zE (-n)).ofLp k) = c' i - c' j + zv n := by
      funext k; simp [c', zE, zv]; ring
    rwa [e] at h2
  obtain ⟨q, v, hv, hfree⟩ := three_free hroot c' ρ hpos hhalf hd
  refine ⟨WithLp.toLp 2 q, WithLp.toLp 2 v, ?_, ?_⟩
  · intro h; apply hv
    have := congrArg WithLp.ofLp h
    simpa using this
  intro i n t
  have h := hfree i n t
  have e : (fun k => (WithLp.toLp 2 q + t • WithLp.toLp 2 v : E3).ofLp k - (c i + zE n).ofLp k) =
      q + t • v - (c' i + zv n) := by
    funext k; simp [c', zE, zv]
  have hd2 : ρ i ^ 2 ≤ dist (WithLp.toLp 2 q + t • WithLp.toLp 2 v) (c i + zE n) ^ 2 := by
    rw [dist_sq_nsq, e]; exact h
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg hd2

end

end Horizon.LB4
