/-
  LBEq5, layer 3: from an arbitrary configuration of four equal balls to the normalised domain
  covered by the certificate.

  Reductions: (1) choose a closest pair (i₀, j₀) of centres modulo ℤ³; (2) relabel so that it is
  (1, 0) and translate c_{j₀} to the origin; (3) apply a signed coordinate permutation making the
  reduced difference c₁ non-negative and sorted (so c₁ ∈ [0,1/2]³); (4) reduce c₂, c₃ into [0,1)³;
  (5) swap c₂, c₃ if needed.  Free lines and the hypotheses transfer along each step.
-/
import Horizon.LBEq5.Sound
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fin.Tuple.Sort

namespace Horizon.LBEq5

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

/-! ### Transfer of free lines and of the pair hypothesis -/

/-- If `c' k = A (c (σ k) - b) + zv (m k)`, a free line for `c'` gives one for `c`. -/
lemma free_transfer (c c' : Fin 4 → R3) (σ : Equiv.Perm (Fin 4)) (g : SP) (b : R3)
    (m : Fin 4 → Fin 3 → ℤ) (hc : ∀ k, c' k = g.A (c (σ k) - b) + zv (m k)) (r : ℝ)
    (h : Free c' r) : Free c r := by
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
  rw [e, g.nsq_A] at key
  exact key

/-- The pair hypothesis transfers along the same maps. -/
lemma pair_transfer (c c' : Fin 4 → R3) (σ : Equiv.Perm (Fin 4)) (g : SP) (b : R3)
    (m : Fin 4 → Fin 3 → ℤ) (hc : ∀ k, c' k = g.A (c (σ k) - b) + zv (m k)) (ρ : ℝ)
    (h : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, ρ ≤ nsq (c i - c j + zv n)) :
    ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, ρ ≤ nsq (c' i - c' j + zv n) := by
  intro i j hij n
  have e : c' i - c' j + zv n = g.A (c (σ i) - c (σ j)) + zv (m i - m j + n) := by
    rw [hc i, hc j, g.A_sub]
    funext k; simp [zv, SP.A]; ring
  rw [e, g.nsq_A_add, g.B_zv]
  exact h _ _ (fun e' => hij (σ.injective e')) _

/-! ### Step 1: a closest pair -/

def rd (x : R3) : Fin 3 → ℤ := fun k => round (x k)

lemma round_min (x : R3) (n : Fin 3 → ℤ) : nsq (x - zv (rd x)) ≤ nsq (x + zv n) := by
  simp only [nsq, zv, rd, Pi.sub_apply, Pi.add_apply]
  have h : ∀ k, (x k - (round (x k) : ℝ)) ^ 2 ≤ (x k + (n k : ℝ)) ^ 2 := by
    intro k
    have := round_le (x k) (-n k)
    push_cast at this
    rw [sub_neg_eq_add] at this
    exact sq_le_sq.mpr this
  linarith [h 0, h 1, h 2]

/-! ### The reduction -/

/-- The normalised statement provided by the certificate (`Good root`), with c₂ ≤ c₃ dropped. -/
lemma normalised (hroot : Good root) (c1 c2 c3 : R3) (r : ℝ)
    (h1 : ∀ k, 0 ≤ c1 k ∧ c1 k ≤ 1 / 2) (h2 : ∀ k, 0 ≤ c2 k ∧ c2 k ≤ 1) (h3 : ∀ k, 0 ≤ c3 k ∧ c3 k ≤ 1)
    (hs1 : c1 0 ≤ c1 1) (hs2 : c1 1 ≤ c1 2)
    (hp : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, nsq c1 ≤ nsq (![0, c1, c2, c3] i - ![0, c1, c2, c3] j + zv n))
    (hr : 4 * r ^ 2 ≤ nsq c1) : Free ![0, c1, c2, c3] r := by
  have inbox : ∀ (a b : R3), (∀ k, 0 ≤ a k ∧ a k ≤ 1) → (∀ k, 0 ≤ b k ∧ b k ≤ 1) →
      InBox root ⟨c1, a, b⟩ := by
    intro a b ha hb k hk
    have hS : ((SC : Int) : ℝ) = 1099511627776 := by norm_num [SC]
    have hS2 : (((SC / 2 : Int)) : ℝ) = 549755813888 := by norm_num [SC]
    interval_cases k <;>
      simp only [root, Bx.l, Bx.h, Cfg.coord, List.getD_cons_zero, List.getD_cons_succ, hS, hS2,
        Int.cast_zero] <;>
      first
      | (obtain ⟨u, v⟩ := h1 0; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h1 1; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := h1 2; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := ha 0; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := ha 1; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := ha 2; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := hb 0; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := hb 1; constructor <;> nlinarith)
      | (obtain ⟨u, v⟩ := hb 2; constructor <;> nlinarith)
  rcases le_total (c2 0) (c3 0) with h23 | h23
  · exact hroot ⟨c1, c2, c3⟩ r (inbox c2 c3 h2 h3) ⟨hs1, hs2, h23, hp, hr⟩
  · -- swap the labels 2 and 3
    have hp' : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ,
        nsq c1 ≤ nsq ((⟨c1, c3, c2⟩ : Cfg).c i - (⟨c1, c3, c2⟩ : Cfg).c j + zv n) := by
      intro i j hij n
      have := hp (Equiv.swap 2 3 i) (Equiv.swap 2 3 j) (fun e => hij ((Equiv.swap 2 3).injective e)) n
      fin_cases i <;> fin_cases j <;> simp_all [Cfg.c, Equiv.swap_apply_of_ne_of_ne]
    have hf := hroot ⟨c1, c3, c2⟩ r (inbox c3 c2 h3 h2) ⟨hs1, hs2, h23, hp', hr⟩
    obtain ⟨q, v, hv, hq⟩ := hf
    refine ⟨q, v, hv, fun i n t => ?_⟩
    have := hq (Equiv.swap 2 3 i) n t
    fin_cases i <;> simp_all [Cfg.c, Equiv.swap_apply_of_ne_of_ne]

/-- **Four equal balls never block every line** (coordinates version). -/
theorem four_equal_free (hroot : Good root) (c : Fin 4 → R3) (r : ℝ)
    (hdisj : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, 4 * r ^ 2 ≤ nsq (c i - c j + zv n)) :
    Free c r := by
  -- (1) a closest pair
  let P : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hPne : P.Nonempty := ⟨(1, 0), by simp [P]⟩
  obtain ⟨⟨i0, j0⟩, hmem, hmin⟩ := P.exists_min_image
    (fun p => nsq (c p.1 - c p.2 - zv (rd (c p.1 - c p.2)))) hPne
  have hij0 : i0 ≠ j0 := by simpa [P] using hmem
  set e : R3 := c i0 - c j0 - zv (rd (c i0 - c j0)) with he
  have emin : ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, nsq e ≤ nsq (c i - c j + zv n) := by
    intro i j hij n
    have h1 := hmin (i, j) (by simp [P, hij])
    exact le_trans h1 (round_min _ n)
  have he_bound : ∀ k, |e k| ≤ 1 / 2 := by
    intro k
    simp only [he, rd, zv, Pi.sub_apply]
    exact abs_sub_round _
  have hre : 4 * r ^ 2 ≤ nsq e := by
    have := hdisj i0 j0 hij0 (-(rd (c i0 - c j0)))
    have e2 : c i0 - c j0 + zv (-(rd (c i0 - c j0))) = e := by
      rw [← zv_neg]; simp [he, sub_eq_add_neg]
    rwa [e2] at this
  -- (3) the signed permutation sorting |e|
  let sg : Fin 3 → ℤ := fun k => if 0 ≤ e k then 1 else -1
  let a : Fin 3 → ℝ := fun k => |e k|
  let g : SP := ⟨sg, fun k => by by_cases h : 0 ≤ e k <;> simp [sg, h], Tuple.sort a⟩
  have hAe : ∀ k, g.A e k = |e (g.π k)| := by
    intro k
    simp only [SP.A, g, sg]
    by_cases h : 0 ≤ e (Tuple.sort a k)
    · rw [if_pos h, abs_of_nonneg h]; simp
    · rw [if_neg h, abs_of_neg (not_le.mp h)]; simp
  have hmono := Tuple.monotone_sort a
  -- (2) the relabelling σ: 0 ↦ j0, 1 ↦ i0
  let i1 := Equiv.swap 0 j0 i0
  have hi1 : i1 ≠ 0 := by
    intro h; apply hij0
    have : Equiv.swap 0 j0 (Equiv.swap 0 j0 i0) = Equiv.swap 0 j0 0 := by rw [show Equiv.swap 0 j0 i0 = 0 from h]
    simpa using this
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 i1).trans (Equiv.swap 0 j0)
  have hσ0 : σ 0 = j0 := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hi1)]
    simp
  have hσ1 : σ 1 = i0 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left, i1]
    simp
  -- (4) the new configuration
  let y : Fin 4 → R3 := fun k => g.A (c (σ k) - c j0)
  let fr : R3 → R3 := fun z k => Int.fract (z k)
  let c' : Fin 4 → R3 := ![0, g.A e, fr (y 2), fr (y 3)]
  let m : Fin 4 → Fin 3 → ℤ := ![0, -(g.Az (rd (c i0 - c j0))),
      -(fun k => ⌊y 2 k⌋), -(fun k => ⌊y 3 k⌋)]
  have hc0 : c' 0 = g.A (c (σ 0) - c j0) + zv (m 0) := by
    simp [c', m, hσ0, g.A_zero, zv_zero]
  have hc1 : c' 1 = g.A (c (σ 1) - c j0) + zv (m 1) := by
    show g.A e = g.A (c (σ 1) - c j0) + zv (-(g.Az (rd (c i0 - c j0))))
    rw [hσ1, he, g.A_sub, g.A_zv, ← zv_neg, sub_eq_add_neg]
  have hc2 : c' 2 = g.A (c (σ 2) - c j0) + zv (m 2) := by
    show fr (y 2) = y 2 + zv (-(fun k => ⌊y 2 k⌋))
    funext j; simp only [fr, zv, Pi.add_apply, Pi.neg_apply]; unfold Int.fract; push_cast; ring
  have hc3 : c' 3 = g.A (c (σ 3) - c j0) + zv (m 3) := by
    show fr (y 3) = y 3 + zv (-(fun k => ⌊y 3 k⌋))
    funext j; simp only [fr, zv, Pi.add_apply, Pi.neg_apply]; unfold Int.fract; push_cast; ring
  have hc : ∀ k, c' k = g.A (c (σ k) - c j0) + zv (m k) := by
    intro k; fin_cases k
    exacts [hc0, hc1, hc2, hc3]
  -- hypotheses for the normalised statement
  have hp' := pair_transfer c c' σ g (c j0) m hc (nsq e) emin
  have hn1 : nsq (g.A e) = nsq e := g.nsq_A e
  have fr_bd : ∀ z : R3, ∀ k, 0 ≤ fr z k ∧ fr z k ≤ 1 :=
    fun z k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hfree' : Free c' r := by
    have := normalised hroot (g.A e) (fr (y 2)) (fr (y 3)) r
      (fun k => ⟨by rw [hAe]; exact abs_nonneg _, by rw [hAe]; exact he_bound _⟩)
      (fr_bd _) (fr_bd _)
      (by rw [hAe, hAe]; exact hmono (show (0 : Fin 3) ≤ 1 by decide))
      (by rw [hAe, hAe]; exact hmono (show (1 : Fin 3) ≤ 2 by decide))
      (by rw [hn1]; exact hp')
      (by rw [hn1]; exact hre)
    exact this
  exact free_transfer c c' σ g (c j0) m hc r hfree'

end

end Horizon.LBEq5
