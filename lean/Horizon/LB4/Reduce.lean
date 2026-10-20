/-
  LB4, layer 3: from an arbitrary configuration of three balls (any radii) to the normalised domain.

  Reductions: (1) relabel so that the radii decrease (Tuple.sort), translate the largest ball to the
  origin; (2) reduce c₁ - c₀ modulo ℤ³ into [-1/2,1/2]³ and apply a signed coordinate permutation making
  it non-negative and sorted (c₁ ∈ [0,1/2]³); (3) reduce c₂ into [0,1)³.
-/
import Horizon.LB4.Sound
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fin.Tuple.Sort

namespace Horizon.LB4

noncomputable section

lemma nsq_eq_sum (x : R3) : nsq x = ∑ k, x k ^ 2 := by
  simp [nsq, Fin.sum_univ_three]

/-! ### Signed permutations -/

structure SP where
  s : Fin 3 → ℤ
  hs : ∀ k, s k = 1 ∨ s k = -1
  π : Equiv.Perm (Fin 3)

namespace SP

def A (g : SP) (x : R3) : R3 := fun k => (g.s (g.π k) : ℝ) * x (g.π k)
def B (g : SP) (y : R3) : R3 := fun k => (g.s k : ℝ) * y (g.π.symm k)

lemma s_sq (g : SP) (k : Fin 3) : (g.s k : ℝ) * (g.s k : ℝ) = 1 := by
  rcases g.hs k with h | h <;> simp [h]

lemma AB (g : SP) (y : R3) : g.A (g.B y) = y := by
  funext k
  simp only [A, B, Equiv.symm_apply_apply]
  rw [← mul_assoc, g.s_sq, one_mul]

lemma A_add (g : SP) (x y : R3) : g.A (x + y) = g.A x + g.A y := by
  funext k; simp [A]; ring
lemma A_sub (g : SP) (x y : R3) : g.A (x - y) = g.A x - g.A y := by
  funext k; simp [A]; ring
lemma A_smul (g : SP) (t : ℝ) (x : R3) : g.A (t • x) = t • g.A x := by
  funext k; simp [A]; ring
lemma A_zero (g : SP) : g.A 0 = 0 := by
  funext k; simp [A]

lemma nsq_A (g : SP) (x : R3) : nsq (g.A x) = nsq x := by
  rw [nsq_eq_sum, nsq_eq_sum]
  have : ∀ k, (g.A x k) ^ 2 = x (g.π k) ^ 2 := by
    intro k; simp only [A]
    rw [mul_pow, show ((g.s (g.π k) : ℝ)) ^ 2 = 1 by rw [sq, g.s_sq]]; ring
  simp only [this]
  exact Equiv.sum_comp g.π (fun k => x k ^ 2)

def Az (g : SP) (n : Fin 3 → ℤ) : Fin 3 → ℤ := fun k => g.s (g.π k) * n (g.π k)
def Bz (g : SP) (n : Fin 3 → ℤ) : Fin 3 → ℤ := fun k => g.s k * n (g.π.symm k)

lemma A_zv (g : SP) (n : Fin 3 → ℤ) : g.A (zv n) = zv (g.Az n) := by
  funext k; simp [A, Az, zv]
lemma B_zv (g : SP) (n : Fin 3 → ℤ) : g.B (zv n) = zv (g.Bz n) := by
  funext k; simp [B, Bz, zv]

/-- `nsq (A x + y) = nsq (x + B y)`. -/
lemma nsq_A_add (g : SP) (x y : R3) : nsq (g.A x + y) = nsq (x + g.B y) := by
  conv_lhs => rw [← g.AB y, ← g.A_add]
  exact g.nsq_A _

end SP

lemma zv_add (n m : Fin 3 → ℤ) : zv n + zv m = zv (n + m) := by
  funext k; simp [zv]
lemma zv_neg (n : Fin 3 → ℤ) : -zv n = zv (-n) := by
  funext k; simp [zv]
lemma zv_zero : zv 0 = 0 := by
  funext k; simp [zv]

/-! ### Transfer of free lines and of the disjointness hypothesis -/

lemma free_transfer (c c' : Fin 3 → R3) (r r' : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (g : SP) (b : R3)
    (m : Fin 3 → Fin 3 → ℤ) (hc : ∀ k, c' k = g.A (c (σ k) - b) + zv (m k)) (hr : ∀ k, r' k = r (σ k))
    (h : Free c' r') : Free c r := by
  obtain ⟨q', v', hv', hfree⟩ := h
  refine ⟨g.B q' + b, g.B v', ?_, ?_⟩
  · intro h0; apply hv'
    rw [← g.AB v', h0, g.A_zero]
  intro i n t
  set k := σ.symm i
  have hi : i = σ k := by simp [k]
  have key := hfree k (g.Az n - m k) t
  have e : q' + t • v' - (c' k + zv (g.Az n - m k)) =
      g.A (g.B q' + b + t • g.B v' - (c i + zv n)) := by
    rw [hc k, ← hi]
    simp only [g.A_sub, g.A_add, g.A_smul, g.AB, g.A_zv]
    funext j; simp [zv]; ring
  rw [e, g.nsq_A, hr k, ← hi] at key
  exact key

lemma disj_transfer (c c' : Fin 3 → R3) (r r' : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (g : SP) (b : R3)
    (m : Fin 3 → Fin 3 → ℤ) (hc : ∀ k, c' k = g.A (c (σ k) - b) + zv (m k)) (hr : ∀ k, r' k = r (σ k))
    (h : ∀ i j : Fin 3, i ≠ j → 0 < r i → 0 < r j → ∀ n : Fin 3 → ℤ, (r i + r j) ^ 2 ≤ nsq (c i - c j + zv n)) :
    ∀ i j : Fin 3, i ≠ j → 0 < r' i → 0 < r' j → ∀ n : Fin 3 → ℤ, (r' i + r' j) ^ 2 ≤ nsq (c' i - c' j + zv n) := by
  intro i j hij hi hj n
  have e : c' i - c' j + zv n = g.A (c (σ i) - c (σ j)) + zv (m i - m j + n) := by
    rw [hc i, hc j, g.A_sub]
    funext k; simp [zv, SP.A]; ring
  rw [e, g.nsq_A_add, g.B_zv, hr i, hr j]
  rw [hr i] at hi; rw [hr j] at hj
  exact h _ _ (fun e' => hij (σ.injective e')) hi hj _

def rd (x : R3) : Fin 3 → ℤ := fun k => round (x k)

lemma round_abs (x : R3) (k : Fin 3) : |(x - zv (rd x)) k| ≤ 1 / 2 := by
  simp only [rd, zv, Pi.sub_apply]; exact abs_sub_round _

/-- The normalised statement provided by the certificate. -/
lemma normalised (hroot : Good root) (c1 c2 : R3) (r0 r1 r2 : ℝ)
    (h1 : ∀ k, 0 ≤ c1 k ∧ c1 k ≤ 1 / 2) (h2 : ∀ k, 0 ≤ c2 k ∧ c2 k ≤ 1)
    (hr : ∀ r ∈ [r0, r1, r2], 0 ≤ r ∧ r ≤ 1 / 2)
    (hs1 : c1 0 ≤ c1 1) (hs2 : c1 1 ≤ c1 2) (ho1 : r1 ≤ r0) (ho2 : r2 ≤ r1)
    (hd : ∀ i j : Fin 3, i ≠ j → 0 < ![r0, r1, r2] i → 0 < ![r0, r1, r2] j → ∀ n : Fin 3 → ℤ,
      (![r0, r1, r2] i + ![r0, r1, r2] j) ^ 2 ≤ nsq (![0, c1, c2] i - ![0, c1, c2] j + zv n)) :
    Free ![0, c1, c2] ![r0, r1, r2] := by
  have hS : ((SC : Int) : ℝ) = 1099511627776 := by norm_num [SC]
  have hS2 : (((SC / 2 : Int)) : ℝ) = 549755813888 := by norm_num [SC]
  have q0 := hr r0 (by simp); have q1 := hr r1 (by simp); have q2 := hr r2 (by simp)
  have inbox : InBox root ⟨c1, c2, r0, r1, r2⟩ := by
    intro k hk
    interval_cases k <;>
      simp only [root, Bx.l, Bx.h, Cfg.coord, List.getD_cons_zero, List.getD_cons_succ, hS, hS2,
        Int.cast_zero] <;>
      first
      | (obtain ⟨u, v⟩ := h1 0; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h1 1; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h1 2; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h2 0; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h2 1; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h2 2; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := q0; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := q1; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := q2; constructor <;> nlinarith)
  exact hroot ⟨c1, c2, r0, r1, r2⟩ inbox ⟨hs1, hs2, ho1, ho2, hd⟩

/-- **Three balls of any radii never block every line** (coordinates version). -/
theorem three_free (hroot : Good root) (c : Fin 3 → R3) (ρ : Fin 3 → ℝ)
    (hpos : ∀ i, 0 ≤ ρ i) (hhalf : ∀ i, ρ i ≤ 1 / 2)
    (hdisj : ∀ i j : Fin 3, i ≠ j → 0 < ρ i → 0 < ρ j → ∀ n : Fin 3 → ℤ,
      (ρ i + ρ j) ^ 2 ≤ nsq (c i - c j + zv n)) :
    Free c ρ := by
  -- (1) radii in decreasing order: σ k = π (rev k) with ρ ∘ π monotone
  let π := Tuple.sort ρ
  have hmono := Tuple.monotone_sort ρ
  let σ : Equiv.Perm (Fin 3) := Fin.revPerm.trans π
  have hσ : ∀ k, σ k = π (Fin.rev k) := fun k => rfl
  have o1 : ρ (σ 1) ≤ ρ (σ 0) := by
    rw [hσ, hσ]; exact hmono (show Fin.rev (1 : Fin 3) ≤ Fin.rev 0 by decide)
  have o2 : ρ (σ 2) ≤ ρ (σ 1) := by
    rw [hσ, hσ]; exact hmono (show Fin.rev (2 : Fin 3) ≤ Fin.rev 1 by decide)
  -- (2) reduce c₁ - c₀ and sort it
  set e : R3 := c (σ 1) - c (σ 0) - zv (rd (c (σ 1) - c (σ 0))) with he
  have he_bound : ∀ k, |e k| ≤ 1 / 2 := fun k => round_abs _ k
  let sg : Fin 3 → ℤ := fun k => if 0 ≤ e k then 1 else -1
  let a : Fin 3 → ℝ := fun k => |e k|
  let g : SP := ⟨sg, fun k => by by_cases h : 0 ≤ e k <;> simp [sg, h], Tuple.sort a⟩
  have hAe : ∀ k, g.A e k = |e (g.π k)| := by
    intro k
    simp only [SP.A, g, sg]
    by_cases h : 0 ≤ e (Tuple.sort a k)
    · rw [if_pos h, abs_of_nonneg h]; simp
    · rw [if_neg h, abs_of_neg (not_le.mp h)]; simp
  have hmonoA := Tuple.monotone_sort a
  -- (3) the new configuration
  let y : R3 := g.A (c (σ 2) - c (σ 0))
  let fr : R3 → R3 := fun z k => Int.fract (z k)
  let c' : Fin 3 → R3 := ![0, g.A e, fr y]
  let r' : Fin 3 → ℝ := ![ρ (σ 0), ρ (σ 1), ρ (σ 2)]
  let m : Fin 3 → Fin 3 → ℤ := ![0, -(g.Az (rd (c (σ 1) - c (σ 0)))), -(fun k => ⌊y k⌋)]
  have hc0 : c' 0 = g.A (c (σ 0) - c (σ 0)) + zv (m 0) := by
    simp [c', m, g.A_zero, zv_zero]
  have hc1 : c' 1 = g.A (c (σ 1) - c (σ 0)) + zv (m 1) := by
    show g.A e = g.A (c (σ 1) - c (σ 0)) + zv (-(g.Az (rd (c (σ 1) - c (σ 0)))))
    rw [he, g.A_sub, g.A_zv, ← zv_neg, sub_eq_add_neg]
  have hc2 : c' 2 = g.A (c (σ 2) - c (σ 0)) + zv (m 2) := by
    show fr y = y + zv (-(fun k => ⌊y k⌋))
    funext j; simp only [fr, zv, Pi.add_apply, Pi.neg_apply]; unfold Int.fract; push_cast; ring
  have hc : ∀ k, c' k = g.A (c (σ k) - c (σ 0)) + zv (m k) := by
    intro k; fin_cases k
    exacts [hc0, hc1, hc2]
  have hr : ∀ k, r' k = ρ (σ k) := by
    intro k; fin_cases k <;> rfl
  have hd' := disj_transfer c c' ρ r' σ g (c (σ 0)) m hc hr hdisj
  have fr_bd : ∀ z : R3, ∀ k, 0 ≤ fr z k ∧ fr z k ≤ 1 :=
    fun z k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hfree' : Free c' r' := by
    apply normalised hroot (g.A e) (fr y) (ρ (σ 0)) (ρ (σ 1)) (ρ (σ 2))
      (fun k => ⟨by rw [hAe]; exact abs_nonneg _, by rw [hAe]; exact he_bound _⟩)
      (fr_bd _)
      (by intro r hrm; simp at hrm; rcases hrm with h | h | h <;> subst h <;> exact ⟨hpos _, hhalf _⟩)
      (by rw [hAe, hAe]; exact hmonoA (show (0 : Fin 3) ≤ 1 by decide))
      (by rw [hAe, hAe]; exact hmonoA (show (1 : Fin 3) ≤ 2 by decide))
      o1 o2 hd'
  exact free_transfer c c' ρ r' σ g (c (σ 0)) m hc hr hfree'

end

end Horizon.LB4
