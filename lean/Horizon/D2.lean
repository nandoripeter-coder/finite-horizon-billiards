/-
  **d = 2: the fewest disks for a finite-horizon table on ℝ²/ℤ² is 2**, for equal and for unequal radii.

  * `d2_one_disk_free`: a single disk (any radius, disjoint from its own translates) leaves a free line.
  * `d2_two_equal_disks`: the disks of radius 8/25 about (0,0) and (1/2, 2/5) have pairwise disjoint
    ℤ²-translates and every line of ℝ² meets one of them.

  Proof of the second statement: for a line `p + t v`, let G = ⟨v₀, v₁⟩ ⊂ ℝ (an additive subgroup).
  The distance from `w` to the line is |s(p) - s(w)| / |v| with s(z) = z₀ v₁ - z₁ v₀, and s(n) ranges over
  G for n ∈ ℤ².  If G is dense, a translate of the disk at 0 is close enough.  Otherwise G = dℤ, so
  v = d (B, A) with A, B ∈ ℤ, and a one-dimensional covering argument with the two centres finishes:
  for A² + B² ≥ 3 the disk at 0 suffices, and the 8 directions with |A|, |B| ≤ 1 are checked by hand.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.Order.Round

namespace Horizon.D2

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def z2 (n : Fin 2 → ℤ) : E2 := WithLp.toLp 2 (fun k => (n k : ℝ))
def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

lemma dist_sq (x y : E2) : dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-! ### One disk is not enough -/

theorem d2_one_disk_free (c : E2) (r : ℝ)
    (hdisj : ∀ n : Fin 2 → ℤ, n ≠ 0 → 2 * r ≤ dist c (c + z2 n)) :
    ∃ q v : E2, v ≠ 0 ∧ ∀ (n : Fin 2 → ℤ) (t : ℝ), r ≤ dist (q + t • v) (c + z2 n) := by
  have hr : r ≤ 1 / 2 := by
    have h := hdisj ![1, 0] (by intro h; have := congrFun h 0; simp at this)
    have e : dist c (c + z2 ![1, 0]) = 1 := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
      simp [z2, Fin.sum_univ_two]
    linarith
  refine ⟨c + pt (1 / 2) 0, pt 0 1, ?_, ?_⟩
  · intro h; have := congrArg (fun w : E2 => w.ofLp 1) h; simp [pt] at this
  intro n t
  rcases le_or_gt r 0 with h0 | h0
  · exact le_trans h0 dist_nonneg
  have key : (1 / 2 : ℝ) ^ 2 ≤ dist (c + pt (1 / 2) 0 + t • pt 0 1) (c + z2 n) ^ 2 := by
    rw [dist_sq]
    simp only [z2, pt, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 - (n 0 : ℝ)) ^ 2 := by
      rcases le_or_gt (n 0) 0 with h | h
      · have : (n 0 : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      · have : (1 : ℝ) ≤ n 0 := by exact_mod_cast h
        nlinarith
    nlinarith [sq_nonneg (c.ofLp 1 + 0 + t * 1 - (c.ofLp 1 + (n 1 : ℝ)))]
  have : r ^ 2 ≤ dist (c + pt (1 / 2) 0 + t • pt 0 1) (c + z2 n) ^ 2 := by nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg this

/-! ### Two equal disks are enough -/

def cc : Fin 2 → E2 := ![pt 0 0, pt (1 / 2) (2 / 5)]
def rr : ℝ := 8 / 25

/-- 1-D covering by the points 0 and τ (mod 1): distance < R whenever both gaps are < 2R. -/
lemma two_points (σ τ b : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hb1 : τ / 2 ≤ b) (hb2 : (1 - τ) / 2 ≤ b) :
    ∃ (j : Bool) (m : ℤ), |σ - (if j then τ else 0) - m| ≤ b := by
  set u := σ - ⌊σ⌋ with hu
  have u0 : 0 ≤ u := by simp [hu, Int.floor_le]
  have u1 : u < 1 := by simp only [hu]; linarith [Int.lt_floor_add_one σ]
  by_cases c1 : u ≤ τ / 2
  · refine ⟨false, ⌊σ⌋, ?_⟩; simp only [Bool.false_eq_true, if_false, sub_zero]
    rw [abs_le]; constructor <;> linarith
  by_cases c2 : u ≤ (1 + τ) / 2
  · refine ⟨true, ⌊σ⌋, ?_⟩; simp only [if_true]
    rw [abs_le]; constructor <;> linarith
  · refine ⟨false, ⌊σ⌋ + 1, ?_⟩; simp only [Bool.false_eq_true, if_false, sub_zero]; push_cast
    rw [abs_le]; constructor <;> linarith

/-- the integer-direction covering statement: σ₁ = A/2 - 2B/5 is the value of s/d at the second centre. -/
lemma int_dir (σ : ℝ) (A B : ℤ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ (j : Bool) (m : ℤ),
      (σ - (if j then (A : ℝ) * (1 / 2) - (B : ℝ) * (2 / 5) else 0) - m) ^ 2 < rr ^ 2 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) := by
  unfold rr
  by_cases hbig : 3 ≤ A ^ 2 + B ^ 2
  · refine ⟨false, round σ, ?_⟩
    simp only [Bool.false_eq_true, if_false, sub_zero]
    have h1 := abs_sub_round σ
    have h2 : (σ - round σ) ^ 2 ≤ 1 / 4 := by
      have := sq_abs (σ - round σ); nlinarith [abs_nonneg (σ - round σ)]
    have h3 : (3 : ℝ) ≤ (A : ℝ) ^ 2 + (B : ℝ) ^ 2 := by exact_mod_cast hbig
    nlinarith
  · push_neg at hbig
    have hA : -1 ≤ A ∧ A ≤ 1 := by constructor <;> nlinarith [sq_nonneg B]
    have hB : -1 ≤ B ∧ B ≤ 1 := by constructor <;> nlinarith [sq_nonneg A]
    obtain ⟨hA1, hA2⟩ := hA; obtain ⟨hB1, hB2⟩ := hB
    -- reduce σ₁ mod 1 to τ ∈ [0,1] with a known integer shift k, and apply two_points
    have go : ∀ (τ : ℝ) (k : ℤ) (b R2 : ℝ),
        (A : ℝ) * (1 / 2) - (B : ℝ) * (2 / 5) = τ + k → 0 ≤ τ → τ ≤ 1 → τ / 2 ≤ b → (1 - τ) / 2 ≤ b →
        b ^ 2 < R2 → R2 = (8 / 25) ^ 2 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) → 0 ≤ b →
        ∃ (j : Bool) (m : ℤ),
          (σ - (if j then (A : ℝ) * (1 / 2) - (B : ℝ) * (2 / 5) else 0) - m) ^ 2 < (8 / 25) ^ 2 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) := by
      intro τ k b R2 hτ h0 h1 hb1 hb2 hR hR2 hb0
      obtain ⟨j, m, hm⟩ := two_points σ τ b h0 h1 hb1 hb2
      cases j
      · refine ⟨false, m, ?_⟩
        simp only [Bool.false_eq_true, if_false] at hm ⊢
        rw [← hR2]
        have := sq_abs (σ - 0 - m); nlinarith [abs_nonneg (σ - 0 - m)]
      · refine ⟨true, m - k, ?_⟩
        simp only [if_true] at hm ⊢
        rw [hτ, ← hR2]; push_cast
        have e : σ - (τ + k) - (m - k) = σ - τ - m := by ring
        rw [e]
        have := sq_abs (σ - τ - m); nlinarith [abs_nonneg (σ - τ - m)]
    interval_cases A <;> interval_cases B <;> simp at hAB
    · exact go (9 / 10) (-1) (9 / 20) ((8 / 25) ^ 2 * 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (1 / 2) (-1) (1 / 4) ((8 / 25) ^ 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (1 / 10) (-1) (9 / 20) ((8 / 25) ^ 2 * 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (2 / 5) (0) (3 / 10) ((8 / 25) ^ 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (3 / 5) (-1) (3 / 10) ((8 / 25) ^ 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (9 / 10) (0) (9 / 20) ((8 / 25) ^ 2 * 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (1 / 2) (0) (1 / 4) ((8 / 25) ^ 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)
    · exact go (1 / 10) (0) (9 / 20) ((8 / 25) ^ 2 * 2) (by push_cast; norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num) (by norm_num)

/-- distance from `w` to the line `p + t v`, attained at the foot of the perpendicular. -/
lemma foot (p v w : E2) (hv : v ≠ 0) :
    ∃ t : ℝ, dist (p + t • v) w ^ 2 * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) =
      ((p.ofLp 0 - w.ofLp 0) * v.ofLp 1 - (p.ofLp 1 - w.ofLp 1) * v.ofLp 0) ^ 2 := by
  have hv2 : (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 ≠ 0 := by
    intro h; apply hv
    have h0 : v.ofLp 0 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    have h1 : v.ofLp 1 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    ext k; fin_cases k <;> simp [h0, h1]
  refine ⟨((w.ofLp 0 - p.ofLp 0) * v.ofLp 0 + (w.ofLp 1 - p.ofLp 1) * v.ofLp 1) /
      ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2), ?_⟩
  rw [dist_sq]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem d2_two_equal_disks :
    (∀ (i j : Fin 2) (n : Fin 2 → ℤ), (i ≠ j ∨ n ≠ 0) → 2 * rr < dist (cc i) (cc j + z2 n)) ∧
    (∀ q v : E2, v ≠ 0 → ∃ (i : Fin 2) (n : Fin 2 → ℤ) (t : ℝ), dist (q + t • v) (cc i + z2 n) < rr) := by
  constructor
  · -- disjointness: squared distances ≥ 0.41 > (16/25)²
    intro i j n hne
    have hsq : (2 * rr) ^ 2 < dist (cc i) (cc j + z2 n) ^ 2 := by
      rw [dist_sq]
      have int_sq : ∀ (a : ℝ) (k : ℤ) (lo : ℝ), 0 ≤ lo → lo ≤ |a| → (∀ k' : ℤ, lo ≤ |a - k'|) →
          lo ^ 2 ≤ (a - k) ^ 2 := by
        intro a k lo hlo _ h; have := h k; have := sq_abs (a - k); nlinarith [abs_nonneg (a - k)]
      unfold rr
      fin_cases i <;> fin_cases j <;>
        simp only [cc, pt, z2, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hne ⊢
      · -- same ball, n ≠ 0: some coordinate is a nonzero integer
        have hn : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
          by_contra h; push_neg at h; apply hne.resolve_left (by simp); funext k; fin_cases k <;> simp [h]
        rcases hn with h | h
        · have : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ n 0 ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
            exact_mod_cast this
          nlinarith [sq_nonneg ((n 1 : ℝ))]
        · have : (1 : ℝ) ≤ (n 1 : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ n 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
            exact_mod_cast this
          nlinarith [sq_nonneg ((n 0 : ℝ))]
      · have a0 : (1 / 2 : ℝ) ^ 2 ≤ (0 - (1 / 2 + (n 0 : ℝ))) ^ 2 := by
          rcases le_or_gt (n 0) (-1) with h | h
          · have : (n 0 : ℝ) ≤ -1 := by exact_mod_cast h
            nlinarith
          · have : (0 : ℝ) ≤ n 0 := by exact_mod_cast (show (0 : ℤ) ≤ n 0 by omega)
            nlinarith
        have a1 : (2 / 5 : ℝ) ^ 2 ≤ (0 - (2 / 5 + (n 1 : ℝ))) ^ 2 := by
          rcases le_or_gt (n 1) (-1) with h | h
          · have : (n 1 : ℝ) ≤ -1 := by exact_mod_cast h
            nlinarith
          · have : (0 : ℝ) ≤ n 1 := by exact_mod_cast (show (0 : ℤ) ≤ n 1 by omega)
            nlinarith
        nlinarith
      · have a0 : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 - (0 + (n 0 : ℝ))) ^ 2 := by
          rcases le_or_gt (n 0) 0 with h | h
          · have : (n 0 : ℝ) ≤ 0 := by exact_mod_cast h
            nlinarith
          · have : (1 : ℝ) ≤ n 0 := by exact_mod_cast h
            nlinarith
        have a1 : (2 / 5 : ℝ) ^ 2 ≤ (2 / 5 - (0 + (n 1 : ℝ))) ^ 2 := by
          rcases le_or_gt (n 1) 0 with h | h
          · have : (n 1 : ℝ) ≤ 0 := by exact_mod_cast h
            nlinarith
          · have : (1 : ℝ) ≤ n 1 := by exact_mod_cast h
            nlinarith
        nlinarith
      · have hn : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
          by_contra h; push_neg at h; apply hne.resolve_left (by simp); funext k; fin_cases k <;> simp [h]
        rcases hn with h | h
        · have : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ n 0 ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
            exact_mod_cast this
          nlinarith [sq_nonneg ((n 1 : ℝ))]
        · have : (1 : ℝ) ≤ (n 1 : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ n 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
            exact_mod_cast this
          nlinarith [sq_nonneg ((n 0 : ℝ))]
    have h0 : (0 : ℝ) ≤ 2 * rr := by unfold rr; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq
  · -- every line meets a disk
    intro q v hv
    set v0 := v.ofLp 0; set v1 := v.ofLp 1
    have hvv : 0 < v0 ^ 2 + v1 ^ 2 := by
      rcases lt_or_eq_of_le (show 0 ≤ v0 ^ 2 + v1 ^ 2 by positivity) with h | h
      · exact h
      · exfalso; apply hv
        have h0 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
        have h1 : v1 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
        ext k; fin_cases k <;> simp [v0, v1] at h0 h1 ⊢ <;> assumption
    -- s(z) = z₀ v₁ - z₁ v₀ ; the goal reduces to finding i, n with (s q - s (c i + n))² < r² |v|²
    have reduce : ∀ (i : Fin 2) (n : Fin 2 → ℤ),
        ((q.ofLp 0 - (cc i + z2 n).ofLp 0) * v1 - (q.ofLp 1 - (cc i + z2 n).ofLp 1) * v0) ^ 2 <
          rr ^ 2 * (v0 ^ 2 + v1 ^ 2) →
        ∃ (i : Fin 2) (n : Fin 2 → ℤ) (t : ℝ), dist (q + t • v) (cc i + z2 n) < rr := by
      intro i n h
      obtain ⟨t, ht⟩ := foot q v (cc i + z2 n) hv
      refine ⟨i, n, t, ?_⟩
      have : dist (q + t • v) (cc i + z2 n) ^ 2 < rr ^ 2 := by
        have := ht ▸ h; nlinarith
      have hr : (0 : ℝ) ≤ rr := by unfold rr; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 hr this
    let G : AddSubgroup ℝ := AddSubgroup.closure {v0, v1}
    -- realise an element g = k₀ v₀ + k₁ v₁ of G as s(n) with n = (k₁, -k₀)
    have realise : ∀ g ∈ G, ∃ n : Fin 2 → ℤ, (n 0 : ℝ) * v1 - (n 1 : ℝ) * v0 = g := by
      intro g hg
      obtain ⟨k0, k1, hk⟩ := AddSubgroup.mem_closure_pair.mp hg
      refine ⟨![k1, -k0], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; push_cast
      rw [← hk]; simp [zsmul_eq_mul]; ring
    have sq_of_abs : ∀ x R : ℝ, 0 < R → |x| < R → x ^ 2 < R ^ 2 := by
      intro x R hR h; have := sq_abs x; nlinarith [abs_nonneg x]
    set sq0 := q.ofLp 0 * v1 - q.ofLp 1 * v0 with hsq0
    rcases G.dense_or_cyclic with hd | ⟨d, hdG⟩
    · -- dense: the disk at 0
      have hR : 0 < rr * Real.sqrt (v0 ^ 2 + v1 ^ 2) := by
        unfold rr; positivity
      obtain ⟨g, hgG, hg1, hg2⟩ := hd.exists_between (show sq0 - rr * Real.sqrt (v0 ^ 2 + v1 ^ 2) <
        sq0 + rr * Real.sqrt (v0 ^ 2 + v1 ^ 2) by linarith)
      obtain ⟨n, hn⟩ := realise g hgG
      apply reduce 0 n
      have hs := Real.sq_sqrt hvv.le
      have : ((q.ofLp 0 - (cc 0 + z2 n).ofLp 0) * v1 - (q.ofLp 1 - (cc 0 + z2 n).ofLp 1) * v0) = sq0 - g := by
        simp only [cc, pt, z2, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        rw [hsq0, ← hn]; ring
      rw [this]
      have := sq_of_abs (sq0 - g) _ hR (by rw [abs_lt]; constructor <;> linarith)
      calc (sq0 - g) ^ 2 < (rr * Real.sqrt (v0 ^ 2 + v1 ^ 2)) ^ 2 := this
        _ = rr ^ 2 * (v0 ^ 2 + v1 ^ 2) := by rw [mul_pow, hs]
    · -- cyclic: G = dℤ, v = d (B, A)
      have hmem : ∀ x ∈ G, ∃ k : ℤ, k • d = x := by
        intro x hx; rw [hdG] at hx; exact AddSubgroup.mem_closure_singleton.mp hx
      obtain ⟨B, hB⟩ := hmem v0 (AddSubgroup.subset_closure (by simp))
      obtain ⟨A, hA⟩ := hmem v1 (AddSubgroup.subset_closure (by simp))
      simp only [zsmul_eq_mul] at hA hB
      have hd0 : d ≠ 0 := by intro h; rw [h] at hA hB; simp at hA hB; rw [← hA, ← hB] at hvv; simp at hvv
      have hAB : A ≠ 0 ∨ B ≠ 0 := by
        by_contra h; push_neg at h; rw [h.1] at hA; rw [h.2] at hB; simp at hA hB
        rw [← hA, ← hB] at hvv; simp at hvv
      obtain ⟨j, m, hm⟩ := int_dir (sq0 / d) A B hAB
      have hdm : (m : ℝ) * d ∈ G := by
        rw [hdG]; exact AddSubgroup.mem_closure_singleton.mpr ⟨m, by simp [zsmul_eq_mul]⟩
      obtain ⟨n, hn⟩ := realise _ hdm
      have hv2 : v0 ^ 2 + v1 ^ 2 = d ^ 2 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) := by rw [← hA, ← hB]; ring
      have hd2 : 0 < d ^ 2 := by positivity
      cases j
      · apply reduce 0 n
        have e : ((q.ofLp 0 - (cc 0 + z2 n).ofLp 0) * v1 - (q.ofLp 1 - (cc 0 + z2 n).ofLp 1) * v0) =
            d * (sq0 / d - 0 - m) := by
          simp only [cc, pt, z2, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          have hdd : d * (sq0 / d - 0 - m) = sq0 - d * m := by field_simp; ring
          rw [hdd, hsq0]; linear_combination (-1 : ℝ) * hn
        simp only [Bool.false_eq_true, if_false] at hm
        rw [e, hv2, mul_pow]
        nlinarith
      · apply reduce 1 n
        have e : ((q.ofLp 0 - (cc 1 + z2 n).ofLp 0) * v1 - (q.ofLp 1 - (cc 1 + z2 n).ofLp 1) * v0) =
            d * (sq0 / d - ((A : ℝ) * (1 / 2) - (B : ℝ) * (2 / 5)) - m) := by
          simp only [cc, pt, z2, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          have hdd : d * (sq0 / d - ((A : ℝ) * (1 / 2) - (B : ℝ) * (2 / 5)) - m) =
              sq0 - d * ((A : ℝ) * (1 / 2) - (B : ℝ) * (2 / 5)) - d * m := by field_simp
          rw [hdd, hsq0]; linear_combination (-1 : ℝ) * hn + (1 / 2 : ℝ) * hA - (2 / 5 : ℝ) * hB
        simp only [if_true] at hm
        rw [e, hv2, mul_pow]
        nlinarith

end

end Horizon.D2
