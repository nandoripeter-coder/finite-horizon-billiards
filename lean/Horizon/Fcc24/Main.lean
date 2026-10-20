/-
  **Finite horizon with 24 balls on `ℝ³/ℤ³`** (radii differ): the lift of the six ellipsoids of `Horizon.Ell6`.

  The table is `ballsB` (`Fcc24/Data.lean`, generated from `results/fewballs/fcc6-D2000.json`).
  The trichotomy `every_line_blocked_Z3'` needs three hypotheses about ONE ball list:

    * `MeetsIdx Deq ballsB dirsFull` — the quadtree certificate for the 1858 directions
      (`Verify.checkAll_ok`, layers 1–3, unchanged);
    * `CoversLines Deq ballsB` and `OutsideBlocked Deq ballsB dirsFull` — obtained for the
      16 balls of radius `≥ ρ` (`S = ballsEq`), carried at the common radius `ρ = 34373/200000`, by the
      equal-radius layer 4 ported to this table (`CoverAll`, `OutsideEq`), and TRANSFERRED here:
      each ball of `S` is a ball of `B` with the same centre and a radius at most `B`'s
      (`Verify.S_in_B`, decided), so whatever a ball of `S` blocks, a ball of `B` blocks.
-/
import Horizon.Fcc24.OutsideEq
import Horizon.Fcc24.Verify

namespace Horizon.Fcc24

noncomputable section
open scoped RealInnerProductSpace

/-- Every ball of `S` sits inside a ball of `B` with the same centre. -/
theorem S_inside {s : Ball} (hs : s ∈ ballsEq) :
    ∃ b ∈ ballsB, b.c = s.c ∧ (s.rn : ℝ) / s.rd ≤ (b.rn : ℝ) / b.rd := by
  have h := List.all_eq_true.mp S_in_B s hs
  obtain ⟨b, hb, hbc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbc
  obtain ⟨hc, hle⟩ := hbc
  have hspos : ∀ x ∈ ballsEq, 0 < x.rn ∧ 0 < x.rd := by decide
  obtain ⟨hs1, hs2⟩ := hspos s hs
  obtain ⟨hb1, hb2⟩ := ballsB_pos b hb
  refine ⟨b, hb, hc, ?_⟩
  have hs2' : (0:ℝ) < (s.rd : ℝ) := by exact_mod_cast hs2
  have hb2' : (0:ℝ) < (b.rd : ℝ) := by exact_mod_cast hb2
  rw [div_le_div_iff₀ hs2' hb2']
  exact_mod_cast hle

theorem coversLines_B : CoversLines Deq ballsB := by
  intro n hn s
  obtain ⟨bl, hbl, N₀, hlt⟩ := coversLines_eq n hn s
  obtain ⟨b, hb, hc, hr⟩ := S_inside hbl
  refine ⟨b, hb, N₀, ?_⟩
  rw [hc]
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem outsideBlocked_B : OutsideBlocked Deq ballsB dirsFull := by
  intro p hp0 hprim hmem q
  obtain ⟨x, hx, t, ht⟩ := outsideBlocked_eq p hp0 hprim hmem q
  obtain ⟨bl, hbl, N, rfl⟩ := hx
  obtain ⟨b, hb, hc, hr⟩ := S_inside hbl
  refine ⟨((Deq : ℝ)⁻¹ • b.c.toE + N.toE, (b.rn : ℝ) / b.rd), ⟨b, hb, N, rfl⟩, t, ?_⟩
  rw [hc]
  exact lt_of_lt_of_le ht hr

theorem meetsIdx_B : MeetsIdx Deq ballsB dirsFull := by
  intro d hd q
  have h : checkDir Deq ballsB d = true := by
    have := checkAll_ok
    simp only [checkAll] at this
    exact List.all_eq_true.mp this d hd
  exact line_blocked (by decide) ballsB_pos h q

/-- **No line of `ℝ³` misses the twenty-four balls.** -/
theorem no_free_line_fcc24 (q : E) {v : E} (hv : v ≠ 0) :
    ∃ b ∈ Config Deq ballsB, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  obtain ⟨bl, hbl⟩ := List.exists_mem_of_ne_nil ballsB (by simp [ballsB])
  obtain ⟨h1, h2⟩ := ballsB_pos bl hbl
  exact every_line_blocked_Z3' (by decide) hbl h1 h2
    coversLines_B meetsIdx_B outsideBlocked_B q hv

/-- The twenty-four balls and all their `ℤ³`-translates are pairwise disjoint. -/
theorem config_disjoint_fcc24 {x y : E × ℝ} (hx : x ∈ Config Deq ballsB)
    (hy : y ∈ Config Deq ballsB) (hne : x ≠ y) : x.2 + y.2 < dist x.1 y.1 := by
  obtain ⟨b1, hb1, N1, rfl⟩ := hx
  obtain ⟨b2, hb2, N2, rfl⟩ := hy
  refine disjoint_sound (by decide) cells_okB small_okB disjoint_okB hb1 hb2 N1 N2 ?_
  rintro ⟨hc, hN⟩
  refine hne ?_
  have hr := List.all_eq_true.mp
    (List.all_eq_true.mp (by simpa only [centresOk] using centres_okB) b1 hb1) b2 hb2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with h | ⟨hn, hd⟩
  · exact absurd hc h
  · rw [hc, hN, hn, hd]

/-- **Finite horizon with twenty-four balls.**  The scatterers are pairwise disjoint and every line of
`ℝ³` meets one. -/
theorem finite_horizon_fcc24 :
    (∀ b₁ ∈ Config Deq ballsB, ∀ b₂ ∈ Config Deq ballsB, b₁ ≠ b₂ →
        b₁.2 + b₂.2 < dist b₁.1 b₂.1)
    ∧ ∀ (q : E) (v : E), v ≠ 0 → ∃ b ∈ Config Deq ballsB, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 :=
  ⟨fun _ hx _ hy hne => config_disjoint_fcc24 hx hy hne, fun q _ hv => no_free_line_fcc24 q hv⟩

example : ballsB.length = 24 := by decide

#print axioms finite_horizon_fcc24

end

end Horizon.Fcc24
