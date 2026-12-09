/-
  d = 4: a ℤ⁴-periodic configuration on the grid `1/DG` that is closed under the half-shift
  `h = (1/2,1/2,1/2,1/2)` is the D4*-periodic configuration of half as many balls.

  `twin b` is `b` shifted by `h` and reduced mod 1 (`carry b` is the integer part removed).  If every ball of
  `balls` is a ball of `reps` or the twin of one, and `reps` and their twins lie in `balls`, then
  `Config DG balls = ConfigDst reps`, where `ConfigDst reps` puts a copy of each ball of `reps` at every point of
  `Dst = ℤ⁴ ∪ (ℤ⁴ + h)` (`Generic.Dst`, the lattice D4*).
-/
import Horizon.D4.Generic
import Horizon.D4.GenAssemble
import Horizon.D4.TwinCheck

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

/-- The D4*-periodic configuration: centres `c/DG + λ`, `λ ∈ Dst`. -/
def ConfigDst (reps : List Ball) : Set (E × ℝ) :=
  {x | ∃ b ∈ reps, ∃ l ∈ Dst, x = ((DG : ℝ)⁻¹ • b.c.toE + l, (b.rn : ℝ) / b.rd)}

lemma coord_twin (x n : ℤ) :
    (3000000 : ℝ)⁻¹ * (((x + 1500000) % 3000000 : ℤ) : ℝ) + n
      = (3000000 : ℝ)⁻¹ * x + ((n - (x + 1500000) / 3000000 : ℤ) : ℝ) + 1 / 2 := by
  rw [Int.emod_def]; push_cast; ring

def hvec : Fin 4 → ℤ := fun _ => 1

/-- `cen (twin b) n = cen b (n - carry b) + h`. -/
lemma cen_twin (b : Ball) (n : V4) :
    cen DG (twin b) n = cen DG b ⟨n.a - (carry b).a, n.b - (carry b).b, n.c - (carry b).c,
      n.d - (carry b).d⟩ + (1 / 2 : ℝ) • zvec hvec := by
  ext i; fin_cases i
  · have := coord_twin b.c.a n.a
    simp [cen, twin, carry, V4.toE, zvec, hvec, DG] at this ⊢; linarith
  · have := coord_twin b.c.b n.b
    simp [cen, twin, carry, V4.toE, zvec, hvec, DG] at this ⊢; linarith
  · have := coord_twin b.c.c n.c
    simp [cen, twin, carry, V4.toE, zvec, hvec, DG] at this ⊢; linarith
  · have := coord_twin b.c.d n.d
    simp [cen, twin, carry, V4.toE, zvec, hvec, DG] at this ⊢; linarith

def V4.toZ (n : V4) : Fin 4 → ℤ := ![n.a, n.b, n.c, n.d]

lemma toE_eq_half (n : V4) : n.toE = (1 / 2 : ℝ) • zvec ((2 : ℤ) • n.toZ) := by
  ext i; fin_cases i <;> simp [V4.toE, V4.toZ, zvec]

lemma toE_add_h (n : V4) : n.toE + (1 / 2 : ℝ) • zvec hvec = (1 / 2 : ℝ) • zvec ((2 : ℤ) • n.toZ + hvec) := by
  ext i; fin_cases i <;> simp [V4.toE, V4.toZ, zvec, hvec] <;> ring

lemma cen_eq (b : Ball) (n : V4) : cen DG b n = (DG : ℝ)⁻¹ • b.c.toE + n.toE := rfl

/-- A point of `Dst` is `n` or `n + h` for an integer vector `n`. -/
lemma Dst_cases {l : E} (hl : l ∈ Dst) :
    ∃ n : V4, l = n.toE ∨ l = n.toE + (1 / 2 : ℝ) • zvec hvec := by
  obtain ⟨a, ha, rfl⟩ := hl
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  rcases Int.emod_two_eq_zero_or_one (a 0) with e | e
  · refine ⟨⟨a 0 / 2, a 1 / 2, a 2 / 2, a 3 / 2⟩, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [V4.toE, zvec]
    · have : a 0 = 2 * (a 0 / 2) := by omega
      rw [this]; push_cast; ring_nf; simp
    · have : a 1 = 2 * (a 1 / 2) := by omega
      rw [this]; push_cast; ring_nf; simp
    · have : a 2 = 2 * (a 2 / 2) := by omega
      rw [this]; push_cast; ring_nf; simp
    · have : a 3 = 2 * (a 3 / 2) := by omega
      rw [this]; push_cast; ring_nf; simp
  · refine ⟨⟨a 0 / 2, a 1 / 2, a 2 / 2, a 3 / 2⟩, Or.inr ?_⟩
    ext i; fin_cases i <;> simp [V4.toE, zvec, hvec]
    · have : (a 0 : ℝ) = 2 * ((a 0 / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : a 0 = 2 * (a 0 / 2) + 1)
      rw [this]; ring
    · have : (a 1 : ℝ) = 2 * ((a 1 / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : a 1 = 2 * (a 1 / 2) + 1)
      rw [this]; ring
    · have : (a 2 : ℝ) = 2 * ((a 2 / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : a 2 = 2 * (a 2 / 2) + 1)
      rw [this]; ring
    · have : (a 3 : ℝ) = 2 * ((a 3 / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : a 3 = 2 * (a 3 / 2) + 1)
      rw [this]; ring

lemma int_mem_Dst (n : V4) : n.toE ∈ Dst :=
  ⟨(2 : ℤ) • n.toZ, fun i => by fin_cases i <;> simp [V4.toZ], toE_eq_half n⟩

lemma half_mem_Dst (n : V4) : n.toE + (1 / 2 : ℝ) • zvec hvec ∈ Dst :=
  ⟨(2 : ℤ) • n.toZ + hvec, fun i => by fin_cases i <;> simp [V4.toZ, hvec], toE_add_h n⟩

/-- **ℤ⁴ with twins = D4***: under the split conditions the two periodic configurations coincide. -/
theorem config_eq_dst {balls reps : List Ball}
    (hcov : ∀ b ∈ balls, b ∈ reps ∨ ∃ b0 ∈ reps, twin b0 = b)
    (hin : ∀ b0 ∈ reps, b0 ∈ balls ∧ twin b0 ∈ balls) :
    Config DG balls = ConfigDst reps := by
  ext x; constructor
  · rintro ⟨b, hb, n, rfl⟩
    rcases hcov b hb with h | ⟨b0, hb0, rfl⟩
    · exact ⟨b, h, n.toE, int_mem_Dst n, rfl⟩
    · refine ⟨b0, hb0, _, half_mem_Dst ⟨n.a - (carry b0).a, n.b - (carry b0).b, n.c - (carry b0).c,
        n.d - (carry b0).d⟩, ?_⟩
      rw [cen_twin, cen_eq, add_assoc]; rfl
  · rintro ⟨b, hb, l, hl, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Dst_cases hl
    · exact ⟨b, (hin b hb).1, n, rfl⟩
    · refine ⟨twin b, (hin b hb).2, ⟨n.a + (carry b).a, n.b + (carry b).b, n.c + (carry b).c,
        n.d + (carry b).d⟩, ?_⟩
      rw [cen_twin]
      simp only [add_sub_cancel_right, cen_eq, twin, add_assoc]

lemma eq_of_ballBeq {x y : Ball} (h : ballBeq x y = true) : x = y := by
  obtain ⟨⟨a, b, c, d⟩, rn, rd⟩ := x
  obtain ⟨⟨a', b', c', d'⟩, rn', rd'⟩ := y
  simp only [ballBeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6; rfl

lemma zip_all_of {α β : Type} {l : List α} {l' : List β} {f : α → β → Bool}
    (hl : l.length = l'.length) (h : (l.zip l').all (fun x => f x.1 x.2) = true) :
    ∀ a ∈ l, ∃ b, f a b = true := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < (l.zip l').length := by simp [hl] at hi ⊢; omega
  refine ⟨l'[i]'(by omega), ?_⟩
  have hm := List.all_eq_true.1 h _ (List.getElem_mem hi')
  simpa [List.getElem_zip] using hm

lemma split_of_idx {balls reps : List Ball} {cov : List (Nat × Bool)} {inn : List (Nat × Nat)}
    (h : splitIdx balls reps cov inn = true) :
    (∀ b ∈ balls, b ∈ reps ∨ ∃ b0 ∈ reps, twin b0 = b) ∧
    (∀ b0 ∈ reps, b0 ∈ balls ∧ twin b0 ∈ balls) := by
  simp only [splitIdx, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  constructor
  · intro b hb
    obtain ⟨jf, hjf⟩ := zip_all_of h1 h2 b hb
    unfold okCov at hjf
    split at hjf
    · rename_i b0 hb0
      have hm : b0 ∈ reps := List.mem_of_getElem? hb0
      split at hjf
      · exact Or.inr ⟨b0, hm, eq_of_ballBeq hjf⟩
      · exact Or.inl (eq_of_ballBeq hjf ▸ hm)
    · exact absurd hjf (by simp)
  · intro b0 hb0
    obtain ⟨ii, hii⟩ := zip_all_of h3 h4 b0 hb0
    unfold okIn at hii
    simp only [Bool.and_eq_true] at hii
    obtain ⟨ha, hb⟩ := hii
    constructor
    · split at ha
      · rename_i b hb'
        exact eq_of_ballBeq ha ▸ List.mem_of_getElem? hb'
      · exact absurd ha (by simp)
    · split at hb
      · rename_i b hb'
        exact eq_of_ballBeq hb ▸ List.mem_of_getElem? hb'
      · exact absurd hb (by simp)

end

end Horizon.D4
