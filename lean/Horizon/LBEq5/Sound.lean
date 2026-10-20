/-
  LBEq5, layer 2: soundness of the integer checker for REAL configurations.

  `Good b` : every real configuration (c0 = 0, c1, c2, c3) in the box `b` that satisfies the
  normalisation hypotheses `Hyp` with radius `r` has a free line (`Free`).
  `good_of_check : check b t = true → Good b`.
-/
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Horizon.LBEq5.Check

namespace Horizon.LBEq5

noncomputable section

abbrev R3 := Fin 3 → ℝ

def nsq (x : R3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

def zv (n : Fin 3 → ℤ) : R3 := fun k => (n k : ℝ)

structure Cfg where
  c1 : R3
  c2 : R3
  c3 : R3

def Cfg.c (x : Cfg) : Fin 4 → R3 := ![0, x.c1, x.c2, x.c3]

def Cfg.coord (x : Cfg) : Nat → ℝ
  | 0 => x.c1 0 | 1 => x.c1 1 | 2 => x.c1 2
  | 3 => x.c2 0 | 4 => x.c2 1 | 5 => x.c2 2
  | 6 => x.c3 0 | 7 => x.c3 1 | 8 => x.c3 2
  | _ => 0

def InBox (b : Bx) (x : Cfg) : Prop :=
  ∀ k, k < 9 → (b.l k : ℝ) ≤ (SC : ℝ) * x.coord k ∧ (SC : ℝ) * x.coord k ≤ (b.h k : ℝ)

def Hyp (x : Cfg) (r : ℝ) : Prop :=
  x.c1 0 ≤ x.c1 1 ∧ x.c1 1 ≤ x.c1 2 ∧ x.c2 0 ≤ x.c3 0 ∧
  (∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ, nsq x.c1 ≤ nsq (x.c i - x.c j + zv n)) ∧
  4 * r ^ 2 ≤ nsq x.c1

def Free (c : Fin 4 → R3) (r : ℝ) : Prop :=
  ∃ q v : R3, v ≠ 0 ∧ ∀ (i : Fin 4) (n : Fin 3 → ℤ) (t : ℝ), r ^ 2 ≤ nsq (q + t • v - (c i + zv n))

def Good (b : Bx) : Prop := ∀ x r, InBox b x → Hyp x r → Free x.c r

lemma SC_pos : (0 : ℝ) < (SC : ℝ) := by norm_num [SC]

/-! ### Ball bounds -/

lemma ball_bounds {b : Bx} {x : Cfg} (hb : InBox b x) (i : Fin 4) (k : Fin 3) :
    ((bl b i k : Int) : ℝ) ≤ (SC : ℝ) * x.c i k ∧ (SC : ℝ) * x.c i k ≤ ((bh b i k : Int) : ℝ) := by
  fin_cases i <;> fin_cases k <;>
    simp [bl, bh, Cfg.c] <;>
    exact hb _ (by norm_num)

/-! ### Squares over intervals -/

lemma sq_le_maxsq {a b : Int} {y : ℝ} (h1 : (a : ℝ) ≤ y) (h2 : y ≤ (b : ℝ)) :
    y ^ 2 ≤ ((maxsq a b : Int) : ℝ) := by
  simp only [maxsq]; push_cast
  rcases le_total 0 y with hy | hy
  · have : y ^ 2 ≤ (b : ℝ) * b := by nlinarith
    exact le_trans this (le_max_right _ _)
  · have : y ^ 2 ≤ (a : ℝ) * a := by nlinarith
    exact le_trans this (le_max_left _ _)

lemma minsq_le_sq {a b : Int} {y : ℝ} (h1 : (a : ℝ) ≤ y) (h2 : y ≤ (b : ℝ)) :
    ((minsq a b : Int) : ℝ) ≤ y ^ 2 := by
  unfold minsq
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast; nlinarith
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    push_cast; nlinarith
  · push_cast; positivity

lemma n1_bounds {b : Bx} {x : Cfg} (hb : InBox b x) :
    ((n1lo b : Int) : ℝ) ≤ (SC : ℝ) ^ 2 * nsq x.c1 ∧ (SC : ℝ) ^ 2 * nsq x.c1 ≤ ((n1hi b : Int) : ℝ) := by
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  simp only [Cfg.coord] at h0 h1 h2
  have e : (SC : ℝ) ^ 2 * nsq x.c1 =
      ((SC : ℝ) * x.c1 0) ^ 2 + ((SC : ℝ) * x.c1 1) ^ 2 + ((SC : ℝ) * x.c1 2) ^ 2 := by
    simp only [nsq]; ring
  rw [e]; simp only [n1lo, n1hi]; push_cast
  constructor
  · have := minsq_le_sq h0.1 h0.2; have := minsq_le_sq h1.1 h1.2; have := minsq_le_sq h2.1 h2.2
    linarith
  · have := sq_le_maxsq h0.1 h0.2; have := sq_le_maxsq h1.1 h1.2; have := sq_le_maxsq h2.1 h2.2
    linarith

/-! ### Leaves `ord`, `sym`, `pair` are contradictory -/

lemma good_ord {b : Bx} (h : b.h 1 < b.l 0 ∨ b.h 2 < b.l 1) : Good b := by
  intro x r hb hH
  exfalso
  obtain ⟨o1, o2, -, -, -⟩ := hH
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  simp only [Cfg.coord] at h0 h1 h2
  have hS := SC_pos
  rcases h with h | h
  · have h' : ((b.h 1 : Int) : ℝ) < (b.l 0 : ℝ) := by exact_mod_cast h
    nlinarith
  · have h' : ((b.h 2 : Int) : ℝ) < (b.l 1 : ℝ) := by exact_mod_cast h
    nlinarith

lemma good_sym {b : Bx} (h : b.h 6 < b.l 3) : Good b := by
  intro x r hb hH
  exfalso
  obtain ⟨-, -, o3, -, -⟩ := hH
  have h3 := hb 3 (by norm_num); have h6 := hb 6 (by norm_num)
  simp only [Cfg.coord] at h3 h6
  have h' : ((b.h 6 : Int) : ℝ) < (b.l 3 : ℝ) := by exact_mod_cast h
  nlinarith [SC_pos]

lemma pair_term_bound {b : Bx} {x : Cfg} (hb : InBox b x) (i j : Fin 4) (k : Fin 3) (n : Int) :
    ((SC : ℝ) * (x.c i k - x.c j k + n)) ^ 2 ≤ ((pairTerm b i j k n : Int) : ℝ) := by
  obtain ⟨li, hi⟩ := ball_bounds hb i k
  obtain ⟨lj, hj⟩ := ball_bounds hb j k
  unfold pairTerm
  apply sq_le_maxsq <;> push_cast <;> nlinarith

lemma good_pair {b : Bx} {i j : Nat} {n0 n1 n2 : Int} (h : pairOK b i j n0 n1 n2 = true) : Good b := by
  intro x r hb hH
  exfalso
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi4, hj4⟩, hij⟩, hlt⟩ := h
  obtain ⟨-, -, -, hpair, -⟩ := hH
  have hIJ : (⟨i, hi4⟩ : Fin 4) ≠ ⟨j, hj4⟩ := by
    intro e; apply hij; exact congrArg Fin.val e
  have key := hpair ⟨i, hi4⟩ ⟨j, hj4⟩ hIJ ![n0, n1, n2]
  have t0 := pair_term_bound hb ⟨i, hi4⟩ ⟨j, hj4⟩ 0 n0
  have t1 := pair_term_bound hb ⟨i, hi4⟩ ⟨j, hj4⟩ 1 n1
  have t2 := pair_term_bound hb ⟨i, hi4⟩ ⟨j, hj4⟩ 2 n2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at t0 t1 t2
  have hn := (n1_bounds hb).1
  have hlt' : ((pairTerm b i j 0 n0 + pairTerm b i j 1 n1 + pairTerm b i j 2 n2 : Int) : ℝ) <
      ((n1lo b : Int) : ℝ) := by exact_mod_cast hlt
  push_cast at hlt'
  have e : (SC : ℝ) ^ 2 * nsq (x.c ⟨i, hi4⟩ - x.c ⟨j, hj4⟩ + zv ![n0, n1, n2]) =
      ((SC : ℝ) * (x.c ⟨i, hi4⟩ 0 - x.c ⟨j, hj4⟩ 0 + n0)) ^ 2
        + ((SC : ℝ) * (x.c ⟨i, hi4⟩ 1 - x.c ⟨j, hj4⟩ 1 + n1)) ^ 2
        + ((SC : ℝ) * (x.c ⟨i, hi4⟩ 2 - x.c ⟨j, hj4⟩ 2 + n2)) ^ 2 := by
    simp [nsq, zv]; ring
  have hS2 : (0 : ℝ) < (SC : ℝ) ^ 2 := pow_pos SC_pos 2
  have := mul_le_mul_of_nonneg_left key hS2.le
  linarith

/-! ### The hole leaf -/

lemma delta_le {A B : Int} {y : ℝ} (m : Int) (h1 : (A : ℝ) ≤ (SC : ℝ) * y) (h2 : (SC : ℝ) * y ≤ (B : ℝ)) :
    ((delta A B : Int) : ℝ) ^ 2 ≤ ((SC : ℝ) * y - (SC : ℝ) * m) ^ 2 := by
  unfold delta
  simp only
  split_ifs with hc
  · obtain ⟨hk1, hk2⟩ := hc
    set k := A / SC
    have hk1' : ((k * SC : Int) : ℝ) ≤ A := by exact_mod_cast hk1
    have hk2' : (B : ℝ) ≤ (((k + 1) * SC : Int) : ℝ) := by exact_mod_cast hk2
    push_cast at hk1' hk2' ⊢
    have hS := SC_pos
    rcases le_or_gt m k with hm | hm
    · have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
      have hge : (A : ℝ) - k * SC ≤ (SC : ℝ) * y - (SC : ℝ) * m := by nlinarith
      have h0 : (0 : ℝ) ≤ min ((A : ℝ) - k * SC) (((k : ℝ) + 1) * SC - B) :=
        le_min (by linarith) (by linarith)
      have hle : min ((A : ℝ) - k * SC) (((k : ℝ) + 1) * SC - B) ≤ (SC : ℝ) * y - (SC : ℝ) * m :=
        le_trans (min_le_left _ _) hge
      nlinarith
    · have hm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
      have hge : ((k : ℝ) + 1) * SC - B ≤ (SC : ℝ) * m - (SC : ℝ) * y := by nlinarith
      have h0 : (0 : ℝ) ≤ min ((A : ℝ) - k * SC) (((k : ℝ) + 1) * SC - B) :=
        le_min (by linarith) (by linarith)
      have hle : min ((A : ℝ) - k * SC) (((k : ℝ) + 1) * SC - B) ≤ (SC : ℝ) * m - (SC : ℝ) * y :=
        le_trans (min_le_right _ _) hge
      nlinarith
  · simp; positivity

lemma lin_bounds {b : Bx} {x : Cfg} (hb : InBox b x) (i : Fin 4) (r0 r1 r2 : Int) :
    ((linLo b i r0 r1 r2 : Int) : ℝ) ≤ (SC : ℝ) * (r0 * x.c i 0 + r1 * x.c i 1 + r2 * x.c i 2) ∧
    (SC : ℝ) * (r0 * x.c i 0 + r1 * x.c i 1 + r2 * x.c i 2) ≤ ((linHi b i r0 r1 r2 : Int) : ℝ) := by
  obtain ⟨l0, h0⟩ := ball_bounds hb i 0
  obtain ⟨l1, h1⟩ := ball_bounds hb i 1
  obtain ⟨l2, h2⟩ := ball_bounds hb i 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at l0 h0 l1 h1 l2 h2
  have term : ∀ (r : Int) (lo hi z : ℝ), lo ≤ z → z ≤ hi →
      (if 0 ≤ r then (r : ℝ) * lo else r * hi) ≤ r * z ∧ (r : ℝ) * z ≤ (if 0 ≤ r then (r : ℝ) * hi else r * lo) := by
    intro r lo hi z hl hh
    split_ifs with hr
    · have : (0 : ℝ) ≤ r := by exact_mod_cast hr
      exact ⟨mul_le_mul_of_nonneg_left hl this, mul_le_mul_of_nonneg_left hh this⟩
    · have : (r : ℝ) ≤ 0 := by push_cast; exact_mod_cast (le_of_lt (not_le.mp hr))
      exact ⟨mul_le_mul_of_nonpos_left hh this, mul_le_mul_of_nonpos_left hl this⟩
  have a0 := term r0 _ _ _ l0 h0
  have a1 := term r1 _ _ _ l1 h1
  have a2 := term r2 _ _ _ l2 h2
  simp only [linLo, linHi]
  constructor
  · have e : (SC : ℝ) * (r0 * x.c i 0 + r1 * x.c i 1 + r2 * x.c i 2) =
        r0 * ((SC : ℝ) * x.c i 0) + r1 * ((SC : ℝ) * x.c i 1) + r2 * ((SC : ℝ) * x.c i 2) := by ring
    rw [e]
    have := a0.1; have := a1.1; have := a2.1
    split_ifs at * <;> push_cast <;> linarith
  · have e : (SC : ℝ) * (r0 * x.c i 0 + r1 * x.c i 1 + r2 * x.c i 2) =
        r0 * ((SC : ℝ) * x.c i 0) + r1 * ((SC : ℝ) * x.c i 1) + r2 * ((SC : ℝ) * x.c i 2) := by ring
    rw [e]
    have := a0.2; have := a1.2; have := a2.2
    split_ifs at * <;> push_cast <;> linarith

/-- the witness point `q = Q / S`. -/
def qpt (q0 q1 q2 : Int) : R3 := ![(q0 : ℝ) / SC, (q1 : ℝ) / SC, (q2 : ℝ) / SC]

def ipt (p0 p1 p2 : Int) : R3 := ![(p0 : ℝ), (p1 : ℝ), (p2 : ℝ)]

lemma rowDelta_le {b : Bx} {x : Cfg} (hb : InBox b x) (i : Fin 4) (r0 r1 r2 q0 q1 q2 m : Int) :
    ((rowDelta b i r0 r1 r2 q0 q1 q2 : Int) : ℝ) ^ 2 ≤
      ((SC : ℝ) * (r0 * (qpt q0 q1 q2 0 - x.c i 0) + r1 * (qpt q0 q1 q2 1 - x.c i 1)
        + r2 * (qpt q0 q1 q2 2 - x.c i 2)) - (SC : ℝ) * m) ^ 2 := by
  obtain ⟨hl, hh⟩ := lin_bounds hb i r0 r1 r2
  have hS := SC_pos
  have eq : (SC : ℝ) * (r0 * (qpt q0 q1 q2 0 - x.c i 0) + r1 * (qpt q0 q1 q2 1 - x.c i 1)
        + r2 * (qpt q0 q1 q2 2 - x.c i 2)) =
      ((r0 * q0 + r1 * q1 + r2 * q2 : Int) : ℝ) - (SC : ℝ) * (r0 * x.c i 0 + r1 * x.c i 1 + r2 * x.c i 2) := by
    simp only [qpt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    push_cast
    field_simp
    ring
  unfold rowDelta
  simp only
  apply delta_le m
  · rw [eq]; push_cast; linarith
  · rw [eq]; push_cast; linarith

lemma lagrange3 (a b c p0 p1 p2 : ℝ) :
    (b * p2 - c * p1) ^ 2 + (c * p0 - a * p2) ^ 2 + (a * p1 - b * p0) ^ 2 ≤
      (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a * p0 + b * p1 + c * p2)]

set_option maxHeartbeats 1000000 in
lemma good_hole {b : Bx} {p0 p1 p2 q0 q1 q2 : Int} (h : holeOK b p0 p1 p2 q0 q1 q2 = true) : Good b := by
  intro x r hb hH
  obtain ⟨-, -, -, -, hr⟩ := hH
  simp only [holeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, h0⟩, h1⟩, h2⟩, h3⟩ := h
  refine ⟨qpt q0 q1 q2, ipt p0 p1 p2, ?_, ?_⟩
  · intro hv
    apply hp
    have e0 := congrFun hv 0; have e1 := congrFun hv 1; have e2 := congrFun hv 2
    simp [ipt] at e0 e1 e2
    simp [e0, e1, e2]
  intro i n t
  have hball : ballOK b i p0 p1 p2 q0 q1 q2 = true := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  simp only [ballOK, decide_eq_true_eq] at hball
  have hPi : (0 : Int) < p0 * p0 + p1 * p1 + p2 * p2 := by
    have : (0 : Int) ≤ p0 * p0 + p1 * p1 + p2 * p2 :=
      add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    exact lt_of_le_of_ne this (Ne.symm hp)
  have hP : (0 : ℝ) < (p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2 := by
    have : ((0 : Int) : ℝ) < ((p0 * p0 + p1 * p1 + p2 * p2 : Int) : ℝ) := by exact_mod_cast hPi
    push_cast at this; nlinarith
  have hball' : ((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * ((n1hi b : Int) : ℝ) ≤
      4 * (((rowDelta b i 0 p2 (-p1) q0 q1 q2 : Int) : ℝ) ^ 2
        + ((rowDelta b i (-p2) 0 p0 q0 q1 q2 : Int) : ℝ) ^ 2
        + ((rowDelta b i p1 (-p0) 0 q0 q1 q2 : Int) : ℝ) ^ 2) := by
    have h' := (Int.cast_le (R := ℝ)).mpr hball
    push_cast at h'; nlinarith [h']
  -- coordinates of u = q + t p - (c_i + n)
  set a : ℝ := (q0 : ℝ) / SC + t * p0 - (x.c i 0 + n 0) with ha
  set bb : ℝ := (q1 : ℝ) / SC + t * p1 - (x.c i 1 + n 1) with hbb
  set cc : ℝ := (q2 : ℝ) / SC + t * p2 - (x.c i 2 + n 2) with hcc
  have hu : nsq (qpt q0 q1 q2 + t • ipt p0 p1 p2 - (x.c i + zv n)) = a ^ 2 + bb ^ 2 + cc ^ 2 := by
    simp [nsq, qpt, ipt, zv, ha, hbb, hcc]
  rw [hu]
  have hS := SC_pos
  have hS2 : (0 : ℝ) < (SC : ℝ) ^ 2 := pow_pos SC_pos 2
  have d0 : ((rowDelta b i 0 p2 (-p1) q0 q1 q2 : Int) : ℝ) ^ 2 ≤ (SC : ℝ) ^ 2 * (bb * p2 - cc * p1) ^ 2 :=
    (rowDelta_le hb i 0 p2 (-p1) q0 q1 q2 (0 * n 0 + p2 * n 1 + (-p1) * n 2)).trans_eq (by
      simp only [qpt, ha, hbb, hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast; field_simp; ring)
  have d1 : ((rowDelta b i (-p2) 0 p0 q0 q1 q2 : Int) : ℝ) ^ 2 ≤ (SC : ℝ) ^ 2 * (cc * p0 - a * p2) ^ 2 :=
    (rowDelta_le hb i (-p2) 0 p0 q0 q1 q2 ((-p2) * n 0 + 0 * n 1 + p0 * n 2)).trans_eq (by
      simp only [qpt, ha, hbb, hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast; field_simp; ring)
  have d2 : ((rowDelta b i p1 (-p0) 0 q0 q1 q2 : Int) : ℝ) ^ 2 ≤ (SC : ℝ) ^ 2 * (a * p1 - bb * p0) ^ 2 :=
    (rowDelta_le hb i p1 (-p0) 0 q0 q1 q2 (p1 * n 0 + (-p0) * n 1 + 0 * n 2)).trans_eq (by
      simp only [qpt, ha, hbb, hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast; field_simp; ring)
  have hn := (n1_bounds hb).2
  have lag := lagrange3 a bb cc p0 p1 p2
  -- |p|² S² |c1|² ≤ |p|² n1hi ≤ 4 Σ δ² ≤ 4 S² Σ cross² ≤ 4 S² |p|² |u|²
  have step1 : ((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * ((SC : ℝ) ^ 2 * nsq x.c1) ≤
      ((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * ((n1hi b : Int) : ℝ) :=
    mul_le_mul_of_nonneg_left hn hP.le
  have step2 : 4 * (((rowDelta b i 0 p2 (-p1) q0 q1 q2 : Int) : ℝ) ^ 2
        + ((rowDelta b i (-p2) 0 p0 q0 q1 q2 : Int) : ℝ) ^ 2
        + ((rowDelta b i p1 (-p0) 0 q0 q1 q2 : Int) : ℝ) ^ 2) ≤
      4 * ((SC : ℝ) ^ 2 * ((bb * p2 - cc * p1) ^ 2 + (cc * p0 - a * p2) ^ 2 + (a * p1 - bb * p0) ^ 2)) := by
    linarith
  have step3 : 4 * ((SC : ℝ) ^ 2 * ((bb * p2 - cc * p1) ^ 2 + (cc * p0 - a * p2) ^ 2 + (a * p1 - bb * p0) ^ 2)) ≤
      4 * ((SC : ℝ) ^ 2 * (((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * (a ^ 2 + bb ^ 2 + cc ^ 2))) := by
    have := mul_le_mul_of_nonneg_left lag hS2.le
    linarith
  have step4 : 4 * r ^ 2 * (((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * (SC : ℝ) ^ 2) ≤
      ((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * ((SC : ℝ) ^ 2 * nsq x.c1) := by
    have := mul_le_mul_of_nonneg_left hr (mul_pos hP hS2).le
    linarith
  have hpos : (0 : ℝ) < 4 * (((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * (SC : ℝ) ^ 2) := by positivity
  have fin : 4 * (((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * (SC : ℝ) ^ 2) * r ^ 2 ≤
      4 * (((p0 : ℝ) ^ 2 + (p1 : ℝ) ^ 2 + (p2 : ℝ) ^ 2) * (SC : ℝ) ^ 2) * (a ^ 2 + bb ^ 2 + cc ^ 2) := by
    linarith [step1, step2, step3, step4, hball']
  exact le_of_mul_le_mul_left fin hpos

/-! ### Splitting and the main soundness theorem -/

lemma getD_set_ne (L : List Int) (k d : Nat) (m : Int) (h : k ≠ d) :
    (L.set d m).getD k 0 = L.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

lemma getD_set_eq (L : List Int) (d : Nat) (m : Int) (h : d < L.length) :
    (L.set d m).getD d 0 = m := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

lemma good_split (b : Bx) (d : Nat) (m : Int) (h1 : Good (b.setHi d m)) (h2 : Good (b.setLo d m)) :
    Good b := by
  intro x r hb hH
  by_cases hd : d < b.lo.length ∧ d < b.hi.length
  · rcases le_total ((SC : ℝ) * x.coord d) (m : ℝ) with hm | hm
    · apply h1 x r _ hH
      intro k hk
      by_cases hkd : k = d
      · subst hkd
        refine ⟨by simpa [Bx.setHi, Bx.l] using (hb k hk).1, ?_⟩
        simp only [Bx.setHi, Bx.h, getD_set_eq _ _ _ hd.2]; exact hm
      · have e2 : (b.setHi d m).h k = b.h k := getD_set_ne _ _ _ _ hkd
        have e1 : (b.setHi d m).l k = b.l k := rfl
        rw [e1, e2]; exact hb k hk
    · apply h2 x r _ hH
      intro k hk
      by_cases hkd : k = d
      · subst hkd
        refine ⟨?_, by simpa [Bx.setLo, Bx.h] using (hb k hk).2⟩
        simp only [Bx.setLo, Bx.l, getD_set_eq _ _ _ hd.1]; exact hm
      · have e1 : (b.setLo d m).l k = b.l k := getD_set_ne _ _ _ _ hkd
        have e2 : (b.setLo d m).h k = b.h k := rfl
        rw [e1, e2]; exact hb k hk
  · -- out of range: one of the setters is the identity on the list it touches
    rcases not_and_or.mp hd with h | h
    · apply h2 x r _ hH
      have e : b.lo.set d m = b.lo := List.set_eq_of_length_le (by omega)
      simpa [Bx.setLo, e] using hb
    · apply h1 x r _ hH
      have e : b.hi.set d m = b.hi := List.set_eq_of_length_le (by omega)
      simpa [Bx.setHi, e] using hb

theorem good_of_check : ∀ (t : T) (b : Bx), check b t = true → Good b
  | .node d l r, b, h => by
      simp only [check, Bool.and_eq_true] at h
      exact good_split b d _ (good_of_check l _ h.1) (good_of_check r _ h.2)
  | .ord, b, h => by
      simp only [check, Bool.or_eq_true, decide_eq_true_eq] at h
      exact good_ord h
  | .sym, b, h => by
      simp only [check, decide_eq_true_eq] at h
      exact good_sym h
  | .pair i j n0 n1 n2, b, h => good_pair h
  | .hole p0 p1 p2 q0 q1 q2, b, h => good_hole h

end

end Horizon.LBEq5
