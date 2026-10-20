/-
  The "no short integer vector" bound (Section 4.5 of the paper; called Theorem A′ in some comments of
  `Reduction.lean`), reduced to integer arithmetic.

  `Reduction.lean` needs, for a primitive direction `p` outside the certificate's index set, a
  pair `u, v` of integer vectors of even coordinate sum -- that is, of the FCC lattice, doubled --
  completing `p` to a basis of `ℝ³` and short in Babai's sense.  This file supplies it, and does
  so with NO real geometry at all: the whole bound collapses to inequalities between
  integers.

  WHY IT COLLAPSES.  Write `pp = ⟪p,p⟫`, `A = pp·‖π_p u‖²` (the first entry of `gram`) and
  `d = det (p,u,v)`.  Two identities do the work:

    * `qv_eq_cross` :  A = |u × p|²  -- Lagrange.  So `A` is the squared length of a NONZERO
      INTEGER VECTOR orthogonal to `p`, which is what bounds it from below;
    * `gram_det` (in `Reduction.lean`) : `AC − B² = pp·d²` -- the covolume, a polynomial identity.

  The Babai quantity of `line_meets_of_short_fcc` is then `‖π_p u‖² + ‖gs‖² = A/pp + d²/A`, and
  the requirement `< 16ρ²` with `ρ = 707/2000` is the integer inequality

      250000·(A² + d²·pp)  <  499849·A·pp .                                    (★)

  Three facts close it:

    1. `3A² ≤ 4·pp·d²` -- HERMITE, from a Gauss-reduced pair.  Reduction is not run as an
       algorithm here: `exists_min_valid` takes the pair MINIMISING `A`, and one rounding step
       then produces a partner with `A ≤ C` and `4B² ≤ A²` for free.  No termination proof.
    2. `d = ±1` if `p` has odd coordinate sum, `d = ±2` if even -- `exists_valid_pair`, from
       Bezout twice plus a parity fix.
    3. `A ≥ 1` always, and `A ≥ 3` when `p` has even coordinate sum -- `three_le_qv_of_even`.
       This is the only place the FCC lattice differs from `ℤ³`, and it is pure parity: the
       three coordinates of `u × p` are congruent mod 2 when `u` and `p` both have even sum, so a
       nonzero `u × p` is either all-odd (length² ≥ 3) or all-even (length² ≥ 4).

  With `d² = 1, A ≥ 1, pp ≥ 3` or `d² = 4, A ≥ 3, pp ≥ 6`, (★) follows from Hermite by a case
  split on `A` -- see `key_inequality`.  The excluded cases are `pp ≤ 2` and `pp = 4`: the first
  is the ⟨100⟩ and ⟨110⟩ directions, which ARE in the index set (⟨100⟩ has Babai quantity exactly
  2, against `16ρ² = 1.999396` -- the certificate is needed there and the margin is 0.03%), and
  the second is empty of primitive vectors.
-/

import Horizon.Check
import Mathlib.Tactic

namespace Horizon

/-! ### Integer vector arithmetic -/

/-- The cross product of two integer vectors. -/
def cross (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- `det (a,b,c) = ⟪a × b, c⟫`. -/
lemma dot_cross_eq_det3 (a b c : V3) : dot (cross a b) c = det3 a b c := by
  simp only [dot, cross, det3]; ring

lemma dot_self_nonneg (n : V3) : 0 ≤ dot n n := by
  simp only [dot]
  have := mul_self_nonneg n.x; have := mul_self_nonneg n.y; have := mul_self_nonneg n.z
  linarith

lemma eq_zero_of_dot_self_eq_zero {n : V3} (h : dot n n = 0) : n = ⟨0, 0, 0⟩ := by
  obtain ⟨x, y, z⟩ := n
  simp only [dot] at h
  have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  simp [mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz]

/-! ### The three integer quantities of a pair

`A`, `B`, `C` are `pp` times the Gram matrix of `π_p u, π_p v`; they are exactly `gram`. -/

/-- `A = pp·‖π_p u‖²`, the first entry of `gram`. -/
def qv (p u : V3) : Int := dot u u * dot p p - dot u p * dot u p

/-- `B = pp·⟪π_p u, π_p v⟫`, the middle entry of `gram`. -/
def bv (p u v : V3) : Int := dot u v * dot p p - dot u p * dot v p

lemma qv_eq_gram (p u v : V3) : qv p u = (gram p u v).1 := rfl
lemma bv_eq_gram (p u v : V3) : bv p u v = (gram p u v).2.1 := rfl
lemma qv_eq_gram' (p u v : V3) : qv p v = (gram p u v).2.2 := rfl

/-- **Lagrange.**  `A` is the squared length of the integer vector `u × p`. -/
lemma qv_eq_cross (p u : V3) : qv p u = dot (cross u p) (cross u p) := by
  simp only [qv, dot, cross]; ring

lemma qv_nonneg (p u : V3) : 0 ≤ qv p u := by
  rw [qv_eq_cross]; exact dot_self_nonneg _

/-- **The covolume identity**, `AC − B² = pp·det²`: a polynomial identity in the nine
coordinates. -/
lemma qv_mul_qv_sub_sq (p u v : V3) :
    qv p u * qv p v - bv p u v * bv p u v = dot p p * (det3 p u v * det3 p u v) := by
  simp only [qv, bv, dot, det3]; ring

/-- If the projection of `u` vanishes then `p, u, v` is degenerate. -/
lemma det3_eq_zero_of_qv_eq_zero {p u : V3} (h : qv p u = 0) (v : V3) : det3 p u v = 0 := by
  have hc : cross u p = ⟨0, 0, 0⟩ := eq_zero_of_dot_self_eq_zero (by rw [← qv_eq_cross]; exact h)
  have : dot (cross u p) v = 0 := by rw [hc]; simp [dot]
  rw [dot_cross_eq_det3] at this
  simp only [det3] at this ⊢
  linarith [this]

/-! ### Parity

`evenSum u` says `u` is in the FCC lattice, doubled: the centres of the four FCC balls are the
half-integer points of even coordinate sum (`fcc_centre`). -/

/-- The coordinate sum of `u` is even. -/
def evenSum (u : V3) : Prop := (u.x + u.y + u.z) % 2 = 0

instance (u : V3) : Decidable (evenSum u) := by unfold evenSum; infer_instance

/-- **The parity of a cross product.**  If `u` and `p` both have even coordinate sum, the three
coordinates of `u × p` are congruent mod 2. -/
lemma cross_parity {u p : V3} (hu : evenSum u) (hp : evenSum p) :
    ((cross u p).x - (cross u p).y) % 2 = 0 ∧ ((cross u p).y - (cross u p).z) % 2 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, u.x + u.y + u.z = 2 * k := ⟨(u.x + u.y + u.z) / 2, by
    have := hu; unfold evenSum at this; omega⟩
  obtain ⟨l, hl⟩ : ∃ l, p.x + p.y + p.z = 2 * l := ⟨(p.x + p.y + p.z) / 2, by
    have := hp; unfold evenSum at this; omega⟩
  constructor
  · have h : (cross u p).x - (cross u p).y = 2 * (k * p.z - l * u.z) := by
      simp only [cross]; linear_combination p.z * hk - u.z * hl
    omega
  · have h : (cross u p).y - (cross u p).z = 2 * (k * p.x - l * u.x) := by
      simp only [cross]; linear_combination p.x * hk - u.x * hl
    omega

/-- A nonzero integer vector whose coordinates are congruent mod 2 has squared length `≥ 3`. -/
lemma three_le_dot_self_of_parity {n : V3} (h1 : (n.x - n.y) % 2 = 0) (h2 : (n.y - n.z) % 2 = 0)
    (hne : dot n n ≠ 0) : 3 ≤ dot n n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, y, z⟩ := n
  simp only [dot] at hlt hne ⊢
  simp only at h1 h2
  have hnn : 0 ≤ x * x + y * y + z * z := by
    have := mul_self_nonneg x; have := mul_self_nonneg y; have := mul_self_nonneg z; linarith
  have bx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have by' : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have bz : -1 ≤ z ∧ z ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  obtain ⟨bx1, bx2⟩ := bx; obtain ⟨by1, by2⟩ := by'; obtain ⟨bz1, bz2⟩ := bz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega

/-- **`A ≥ 3` over the FCC lattice.**  For `p` and `u` of even coordinate sum with `π_p u ≠ 0`,
`A = |u × p|² ≥ 3`.  Over `ℤ³` only `A ≥ 1` holds, and that is the whole difference between the
four FCC balls and the single ball at the origin. -/
lemma three_le_qv_of_even {p u : V3} (hu : evenSum u) (hp : evenSum p) (hne : qv p u ≠ 0) :
    3 ≤ qv p u := by
  rw [qv_eq_cross] at hne ⊢
  obtain ⟨h1, h2⟩ := cross_parity hu hp
  exact three_le_dot_self_of_parity h1 h2 hne

/-- The determinant of three vectors of even coordinate sum is even: they all lie in the
index-two sublattice. -/
lemma det3_even {p u v : V3} (hp : evenSum p) (hu : evenSum u) (hv : evenSum v) :
    det3 p u v % 2 = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, p.x + p.y + p.z = 2 * a := ⟨(p.x + p.y + p.z) / 2, by
    have := hp; unfold evenSum at this; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, u.x + u.y + u.z = 2 * b := ⟨(u.x + u.y + u.z) / 2, by
    have := hu; unfold evenSum at this; omega⟩
  obtain ⟨c, hc⟩ : ∃ c, v.x + v.y + v.z = 2 * c := ⟨(v.x + v.y + v.z) / 2, by
    have := hv; unfold evenSum at this; omega⟩
  have h : det3 p u v = 2 * (a * (u.y * v.z - u.z * v.y) - b * (p.y * v.z - p.z * v.y)
      + c * (p.y * u.z - p.z * u.y)) := by
    simp only [det3]
    linear_combination (u.y * v.z - u.z * v.y) * ha - (p.y * v.z - p.z * v.y) * hb
      + (p.y * u.z - p.z * u.y) * hc
  omega

/-- The coordinate sum and the squared length have the same parity. -/
lemma dot_self_parity (p : V3) : (dot p p - (p.x + p.y + p.z)) % 2 = 0 := by
  have h : ∀ w : Int, ∃ m, w * w - w = 2 * m := fun w =>
    ⟨w * (w - 1) / 2, by
      rcases Int.even_or_odd w with ⟨i, hi⟩ | ⟨i, hi⟩ <;> subst hi <;>
        [skip; skip] <;> ring_nf <;> omega⟩
  obtain ⟨mx, hmx⟩ := h p.x
  obtain ⟨my, hmy⟩ := h p.y
  obtain ⟨mz, hmz⟩ := h p.z
  have : dot p p - (p.x + p.y + p.z) = 2 * (mx + my + mz) := by
    simp only [dot]; linarith
  omega


/-! ### Completing a primitive vector to a basis

Two applications of Bezout.  Writing `g = gcd(p.x, p.y) = s·p.x + t·p.y` and `p.x = g·a'`,
`p.y = g·b'`, the coefficients satisfy `s·a' + t·b' = 1` -- so the SAME pair `(a', b')` that
divides out `g` is the Bezout pair for `(s, t)`, and no third gcd computation is needed.  With
`λ·g + μ·p.z = 1` from primitivity,

    u = (−t, s, 0),   v = (−μa', −μb', λ)   gives   det (p,u,v) = λ·g + μ·p.z = 1 .
-/

/-- **Unimodular completion.**  A primitive integer vector is the first row of an integer matrix
of determinant one. -/
lemma exists_completion {p : V3} (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) :
    ∃ u v : V3, det3 p u v = 1 := by
  by_cases hg : (Int.gcd p.x p.y : ℤ) = 0
  · -- `p.x = p.y = 0`, so `p.z = ±1`
    have hg' : Int.gcd p.x p.y = 0 := by exact_mod_cast hg
    obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hg'
    have hz : p.z.natAbs = 1 := by
      rw [hg] at hprim
      have h2 : Int.gcd (0 : ℤ) p.z = 1 := by exact_mod_cast hprim
      simpa [Int.gcd, Nat.gcd_zero_left] using h2
    refine ⟨⟨1, 0, 0⟩, ⟨0, p.z, 0⟩, ?_⟩
    simp only [det3, hx, hy]
    have : p.z = 1 ∨ p.z = -1 := by omega
    rcases this with h | h <;> rw [h] <;> ring
  · have hgpos : 0 < (Int.gcd p.x p.y : ℤ) :=
      lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hg)
    set g : ℤ := (Int.gcd p.x p.y : ℤ) with hgdef
    set s : ℤ := Int.gcdA p.x p.y with hsdef
    set t : ℤ := Int.gcdB p.x p.y with htdef
    have hbez : g = p.x * s + p.y * t := Int.gcd_eq_gcd_ab p.x p.y
    obtain ⟨a', ha'⟩ : g ∣ p.x := Int.gcd_dvd_left p.x p.y
    obtain ⟨b', hb'⟩ : g ∣ p.y := Int.gcd_dvd_right p.x p.y
    have hst : s * a' + t * b' = 1 := by
      have h : g * (s * a' + t * b') = g * 1 := by
        rw [ha', hb'] at hbez; linear_combination -hbez
      exact mul_left_cancel₀ hgpos.ne' h
    have hgcd2 : Int.gcd g p.z = 1 := by exact_mod_cast hprim
    set lam : ℤ := Int.gcdA g p.z with hlamdef
    set mu : ℤ := Int.gcdB g p.z with hmudef
    have hbez2 : (1 : ℤ) = g * lam + p.z * mu := by
      have h := Int.gcd_eq_gcd_ab g p.z
      rw [hgcd2] at h
      exact_mod_cast h
    refine ⟨⟨-t, s, 0⟩, ⟨-(mu * a'), -(mu * b'), lam⟩, ?_⟩
    simp only [det3]
    linear_combination (-lam) * hbez + (p.z * mu) * hst - hbez2

/-! ### The valid pairs, and one of them -/

/-- The determinant a pair over the FCC lattice can achieve: `1` for a direction of odd
coordinate sum, `2` for one of even sum (where `p` itself lies in the lattice, so the pair spans
only the index-two sublattice). -/
def eOf (p : V3) : Int := if evenSum p then 2 else 1

lemma eOf_pos (p : V3) : 0 < eOf p := by unfold eOf; split <;> norm_num

/-- **A valid pair exists.**  Bezout gives a unimodular completion; the parities are then fixed
by adding `p` (odd case) or doubling (even case), which is what forces `2` rather than `1`. -/
lemma exists_valid_pair {p : V3} (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1) :
    ∃ u v : V3, evenSum u ∧ evenSum v ∧ det3 p u v = eOf p := by
  obtain ⟨u₀, v₀, hdet⟩ := exists_completion hprim
  by_cases hp : evenSum p
  · -- `p` is in the lattice: at least one of `u₀, v₀` is not, or the determinant would be even
    have hne : ¬ (evenSum u₀ ∧ evenSum v₀) := by
      rintro ⟨h1, h2⟩
      have := det3_even hp h1 h2
      omega
    have he : eOf p = 2 := by unfold eOf; simp [hp]
    unfold evenSum at hp hne ⊢
    by_cases hu : (u₀.x + u₀.y + u₀.z) % 2 = 0
    · -- then `v₀` is odd; double it
      have hv : ¬ ((v₀.x + v₀.y + v₀.z) % 2 = 0) := fun h => hne ⟨hu, h⟩
      refine ⟨u₀, ⟨2 * v₀.x, 2 * v₀.y, 2 * v₀.z⟩, hu, by simp, ?_⟩
      rw [he]
      simp only [det3] at hdet ⊢
      linear_combination 2 * hdet
    · by_cases hv : (v₀.x + v₀.y + v₀.z) % 2 = 0
      · refine ⟨⟨2 * u₀.x, 2 * u₀.y, 2 * u₀.z⟩, v₀, by simp, hv, ?_⟩
        rw [he]
        simp only [det3] at hdet ⊢
        linear_combination 2 * hdet
      · -- both odd: `v₀ + u₀` is even, and doubling `u₀` gives `2`
        refine ⟨⟨2 * u₀.x, 2 * u₀.y, 2 * u₀.z⟩,
                ⟨v₀.x + u₀.x, v₀.y + u₀.y, v₀.z + u₀.z⟩, by simp, by simp; omega, ?_⟩
        rw [he]
        simp only [det3] at hdet ⊢
        linear_combination 2 * hdet
  · -- `p` is outside the lattice: adding `p` fixes the parity and leaves the determinant alone
    have he : eOf p = 1 := by unfold eOf; simp [hp]
    unfold evenSum at hp ⊢
    have hpo : (p.x + p.y + p.z) % 2 = 1 := by omega
    refine ⟨if (u₀.x + u₀.y + u₀.z) % 2 = 0 then u₀ else ⟨u₀.x + p.x, u₀.y + p.y, u₀.z + p.z⟩,
            if (v₀.x + v₀.y + v₀.z) % 2 = 0 then v₀ else ⟨v₀.x + p.x, v₀.y + p.y, v₀.z + p.z⟩,
            ?_, ?_, ?_⟩
    · split <;> simp <;> omega
    · split <;> simp <;> omega
    · rw [he]
      split <;> split <;> simp only [det3] at hdet ⊢ <;> linear_combination hdet

/-! ### Gauss reduction, as a minimum rather than as an algorithm

The usual route to a reduced basis is to run the reduction and prove it terminates.  Here the
pair MINIMISING `A` is taken instead -- `Nat.sInf` over a nonempty set of naturals -- and a single
rounding step then delivers both halves of reducedness with no descent argument at all:

  * `4B² ≤ A²` because the partner `v` may be replaced by `v − k·u` with `k` the nearest integer
    to `B/A`, which changes neither `A` nor the determinant;
  * `A ≤ C` because `(v, u)` is a valid pair too, and `A` was minimal over ALL of them.
-/

/-- A pair of FCC vectors completing `p` to a basis, with determinant `±e`. -/
def Valid (p : V3) (e : ℤ) (u v : V3) : Prop :=
  evenSum u ∧ evenSum v ∧ (det3 p u v = e ∨ det3 p u v = -e)

/-- A valid pair whose `A` is least. -/
lemma exists_min_valid {p : V3} {e : ℤ} (h : ∃ u v, Valid p e u v) :
    ∃ u v, Valid p e u v ∧ ∀ u' v', Valid p e u' v' → qv p u ≤ qv p u' := by
  classical
  set S : Set ℕ := {n | ∃ u v, Valid p e u v ∧ (qv p u).toNat = n} with hS
  have hne : S.Nonempty := by
    obtain ⟨u, v, hv⟩ := h
    exact ⟨(qv p u).toNat, u, v, hv, rfl⟩
  obtain ⟨u, v, hval, hEq⟩ := Nat.sInf_mem hne
  refine ⟨u, v, hval, ?_⟩
  intro u' v' hval'
  have hle : sInf S ≤ (qv p u').toNat := Nat.sInf_le ⟨u', v', hval', rfl⟩
  rw [← hEq] at hle
  have h1 : ((qv p u).toNat : ℤ) = qv p u := Int.toNat_of_nonneg (qv_nonneg p u)
  have h2 : ((qv p u').toNat : ℤ) = qv p u' := Int.toNat_of_nonneg (qv_nonneg p u')
  omega

/-- **Hermite in dimension two, over the FCC lattice.**  Some valid pair has
`3A² ≤ 4·pp·e²` -- the shorter side of a reduced basis is at most `(4/3)^{1/4}` times the square
root of the covolume. -/
theorem exists_reduced {p : V3} {e : ℤ} (he : e ≠ 0) (hex : ∃ u v, Valid p e u v) :
    ∃ u v : V3, Valid p e u v ∧ 0 < qv p u ∧
      3 * (qv p u * qv p u) ≤ 4 * dot p p * (e * e) := by
  obtain ⟨u, v, hval, hmin⟩ := exists_min_valid hex
  obtain ⟨hu, hv, hd⟩ := hval
  have hA0 : 0 < qv p u := by
    rcases lt_or_eq_of_le (qv_nonneg p u) with h | h
    · exact h
    · exfalso
      have hz := det3_eq_zero_of_qv_eq_zero h.symm v
      rcases hd with hh | hh <;> rw [hz] at hh <;> omega
  -- one rounding step: `k` is the nearest integer to `B / A`
  set A : ℤ := qv p u with hA
  set B : ℤ := bv p u v with hB
  set k : ℤ := (2 * B + A) / (2 * A) with hkdef
  set v' : V3 := ⟨v.x - k * u.x, v.y - k * u.y, v.z - k * u.z⟩ with hv'def
  have hdet' : det3 p u v' = det3 p u v := by simp only [det3, hv'def]; ring
  have hB' : bv p u v' = B - k * A := by simp only [bv, qv, dot, hv'def, hA, hB]; ring
  have hv'even : evenSum v' := by
    obtain ⟨a, ha⟩ : ∃ a, u.x + u.y + u.z = 2 * a := ⟨(u.x + u.y + u.z) / 2, by
      have := hu; unfold evenSum at this; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, v.x + v.y + v.z = 2 * b := ⟨(v.x + v.y + v.z) / 2, by
      have := hv; unfold evenSum at this; omega⟩
    have : v'.x + v'.y + v'.z = 2 * (b - k * a) := by simp only [hv'def]; linear_combination hb - k * ha
    unfold evenSum; omega
  have hval' : Valid p e u v' := ⟨hu, hv'even, by rw [hdet']; exact hd⟩
  -- the rounding bound `4B'² ≤ A²`
  have h2A : (0 : ℤ) < 2 * A := by omega
  have hdm := Int.mul_ediv_add_emod (2 * B + A) (2 * A)
  have hr0 : 0 ≤ (2 * B + A) % (2 * A) := Int.emod_nonneg _ (by omega)
  have hr1 : (2 * B + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos _ h2A
  have hBr : 2 * (B - k * A) = (2 * B + A) % (2 * A) - A := by
    rw [← hkdef] at hdm; linarith
  have hsq : 4 * ((B - k * A) * (B - k * A)) ≤ A * A := by nlinarith [hBr, hr0, hr1]
  -- minimality, applied to the swapped pair
  have hswap : Valid p e v' u := by
    refine ⟨hv'even, hu, ?_⟩
    have : det3 p v' u = -det3 p u v' := by simp only [det3]; ring
    rw [this, hdet']
    rcases hd with h | h <;> rw [h] <;> omega
  have hAC : A ≤ qv p v' := hmin v' u hswap
  -- the covolume identity for the new pair
  have hcov := qv_mul_qv_sub_sq p u v'
  have hdsq : det3 p u v' * det3 p u v' = e * e := by
    rw [hdet']; rcases hd with h | h <;> (rw [h]; try ring)
  rw [hdsq, ← hA, hB'] at hcov
  refine ⟨u, v', hval', hA0, ?_⟩
  rw [← hA]
  nlinarith [hcov, hAC, hsq, hA0]

/-! ### The closing inequality -/

/-- **(★).**  With `ρ = 707/2000`, the Babai quantity `A/pp + d²/A` is below `16ρ²` in each of the
two cases the FCC lattice presents.  `A ≥ 3` for `d = ±2` is the parity gain of the FCC lattice
over `ℤ³`; without it the case `A = 2` would fail, and with `pp = 2` (the ⟨110⟩ directions) it
fails anyway -- which is why those directions carry a certificate. -/
lemma key_inequality {A pp d : ℤ} (hA : 0 < A) (hpp : 0 < pp)
    (hherm : 3 * (A * A) ≤ 4 * pp * (d * d))
    (hcase : (d * d = 1 ∧ 3 ≤ pp) ∨ (d * d = 4 ∧ 3 ≤ A ∧ 6 ≤ pp)) :
    250000 * (A * A + d * d * pp) < 499849 * (A * pp) := by
  rcases hcase with ⟨hd, hp3⟩ | ⟨hd, hA3, hp6⟩
  · rw [hd] at hherm ⊢
    rcases eq_or_lt_of_le (show (1:ℤ) ≤ A by omega) with h1 | h1
    · -- `A = 1`
      rw [← h1]; ring_nf; linarith
    · -- `A ≥ 2`
      have hA2 : 2 ≤ A := by omega
      have hstep : 1750000 * pp < 1499547 * A * pp := by nlinarith
      nlinarith [hherm, hstep]
  · rw [hd] at hherm ⊢
    rcases eq_or_lt_of_le hA3 with h3 | h3
    · rw [← h3]; ring_nf; linarith
    · rcases eq_or_lt_of_le (show (4:ℤ) ≤ A by omega) with h4 | h4
      · rw [← h4]; ring_nf; linarith
      · have hA5 : 5 ≤ A := by omega
        have hstep : 7000000 * pp < 1499547 * A * pp := by nlinarith
        nlinarith [hherm, hstep]

/-! ### The pair the bound asks for -/

/-- **What `Reduction.lean` consumes.**  For a primitive `p` with `pp ≥ 3` -- and `pp ≥ 6` when
`p` has even coordinate sum -- there is a pair of FCC vectors completing `p` to a basis and
satisfying (★).  Everything above is used exactly once. -/
theorem exists_good_pair {p : V3} (hprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (h3 : 3 ≤ dot p p) (h6 : evenSum p → 6 ≤ dot p p) :
    ∃ u v : V3, evenSum u ∧ evenSum v ∧ det3 p u v ≠ 0 ∧ 0 < qv p u ∧
      250000 * (qv p u * qv p u + det3 p u v * det3 p u v * dot p p)
        < 499849 * (qv p u * dot p p) := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hdet₀⟩ := exists_valid_pair hprim
  obtain ⟨u, v, ⟨hu, hv, hd⟩, hA0, hherm⟩ :=
    exists_reduced (p := p) (e := eOf p) (eOf_pos p).ne' ⟨u₀, v₀, hu₀, hv₀, Or.inl hdet₀⟩
  have hdd : det3 p u v * det3 p u v = eOf p * eOf p := by
    rcases hd with h | h <;> (rw [h]; try ring)
  have hdne : det3 p u v ≠ 0 := by
    have := eOf_pos p
    rcases hd with h | h <;> rw [h] <;> omega
  refine ⟨u, v, hu, hv, hdne, hA0, ?_⟩
  rw [hdd]
  refine key_inequality hA0 (by omega) (by rw [← hdd] at hherm ⊢; exact hherm) ?_
  by_cases hp : evenSum p
  · refine Or.inr ⟨by simp [eOf, hp], three_le_qv_of_even hu hp hA0.ne', h6 hp⟩
  · exact Or.inl ⟨by simp [eOf, hp], h3⟩

end Horizon
