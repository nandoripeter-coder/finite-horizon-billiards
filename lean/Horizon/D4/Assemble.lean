/-
  d = 4, Stage C3 glue: generic lemmas used by the generated census data.

  * `config_shrink`: the configuration of a ball list with every radius reduced by `δ` sits inside the original.
  * `cramer4` and `plane_coeffs`: an integer `P` orthogonal to `n, z` is `(α'' a + β'' b) / Δ` for a basis
    `a, b` of `{n, z}^⊥` (`Δ = det(a, b, n, z) ≠ 0`, Gram(n, z) ≠ 0).
  * `coprime_coeffs`: divide by the gcd; Bezout gives `j α - i β = 1`.
  * `coeff_bound`: `α² Gram(a, b) ≤ |α a + β b|² |b|²`.
  * `parallel`: a decidable test, and its meaning.
-/

import Horizon.D4.Route2
import Horizon.D4.ShrinkDef

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

/-! ### Shrunk radii -/

lemma config_shrink {D : Int} {S : List Ball} {δn δd : Int} (hδd : 0 < δd)
    (hrd : ∀ b ∈ S, 0 < b.rd) {x : E × ℝ} (hx : x ∈ Config D (S.map (shrink δn δd))) :
    ∃ y ∈ Config D S, y.1 = x.1 ∧ y.2 = x.2 + (δn : ℝ) / δd := by
  obtain ⟨b', hb', n, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  refine ⟨(cen D b n, (b.rn : ℝ) / b.rd), ⟨b, hb, n, rfl⟩, rfl, ?_⟩
  have h1 : (b.rd : ℝ) ≠ 0 := by have := hrd b hb; positivity
  have h2 : (δd : ℝ) ≠ 0 := by positivity
  simp only [shrink]; push_cast; field_simp; ring

/-! ### Integer vectors as `V4` -/

def V4.smul (k : Int) (v : V4) : V4 := ⟨k * v.a, k * v.b, k * v.c, k * v.d⟩
def V4.add' (u v : V4) : V4 := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩

lemma toE_smul (k : Int) (v : V4) : (V4.smul k v).toE = (k : ℝ) • v.toE := by
  ext i; fin_cases i <;> simp [V4.smul, V4.toE]
lemma toE_add' (u v : V4) : (V4.add' u v).toE = u.toE + v.toE := by
  ext i; fin_cases i <;> simp [V4.add', V4.toE]

lemma inner_toE' (u v : V4) : ⟪u.toE, v.toE⟫ = (dot u v : ℝ) := by
  simp [V4.toE, dot, PiLp.inner_apply, Fin.sum_univ_four]; ring

/-! ### Cramer -/

lemma cramer4 (a b n z P : V4) :
    V4.smul (det4 a b n z) P = V4.add' (V4.add' (V4.smul (det4 P b n z) a) (V4.smul (det4 a P n z) b))
      (V4.add' (V4.smul (det4 a b P z) n) (V4.smul (det4 a b n P) z)) := by
  simp only [V4.smul, V4.add', det4, det3, V4.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma dot_add' (u v w : V4) : dot (V4.add' u v) w = dot u w + dot v w := by
  simp [dot, V4.add']; ring
lemma dot_smul (k : Int) (u w : V4) : dot (V4.smul k u) w = k * dot u w := by
  simp [dot, V4.smul]; ring

/-- `P ⊥ n, z` and `a, b ⊥ n, z` with `Gram(n, z) ≠ 0`: `Δ P = α'' a + β'' b`. -/
lemma plane_coeffs {a b n z P : V4} (han : dot a n = 0) (haz : dot a z = 0) (hbn : dot b n = 0)
    (hbz : dot b z = 0) (hPn : dot P n = 0) (hPz : dot P z = 0)
    (hG : dot n n * dot z z - dot n z * dot n z ≠ 0) :
    V4.smul (det4 a b n z) P = V4.add' (V4.smul (det4 P b n z) a) (V4.smul (det4 a P n z) b) := by
  have h := cramer4 a b n z P
  set c3 := det4 a b P z
  set c4 := det4 a b n P
  -- pair with n and z
  have e1 := congrArg (fun v => dot v n) h
  have e2 := congrArg (fun v => dot v z) h
  simp only [dot_add', dot_smul, han, haz, hbn, hbz, hPn, hPz] at e1 e2
  have hzn : dot z n = dot n z := by simp [dot]; ring
  have hnn : dot n n = dot n n := rfl
  have : c3 = 0 ∧ c4 = 0 := by
    have e1' : c3 * dot n n + c4 * dot n z = 0 := by rw [← hzn]; linarith
    have e2' : c3 * dot n z + c4 * dot z z = 0 := by linarith
    constructor
    · have : c3 * (dot n n * dot z z - dot n z * dot n z) = 0 := by linear_combination dot z z * e1' - dot n z * e2'
      exact (mul_eq_zero.1 this).resolve_right hG
    · have : c4 * (dot n n * dot z z - dot n z * dot n z) = 0 := by linear_combination dot n n * e2' - dot n z * e1'
      exact (mul_eq_zero.1 this).resolve_right hG
  rw [h, this.1, this.2]
  simp [V4.add', V4.smul]

/-! ### Coprime coefficients -/

lemma coprime_coeffs {A B : Int} (h : A ≠ 0 ∨ B ≠ 0) :
    ∃ g α β i j : Int, 0 < g ∧ A = g * α ∧ B = g * β ∧ j * α - i * β = 1 := by
  have hg0 : Int.gcd A B ≠ 0 := by
    intro h0; rcases h with h | h
    · exact h (Int.gcd_eq_zero_iff.1 h0).1
    · exact h (Int.gcd_eq_zero_iff.1 h0).2
  obtain ⟨α, hα⟩ := Int.gcd_dvd_left (a := A) (b := B)
  obtain ⟨β, hβ⟩ := Int.gcd_dvd_right (a := A) (b := B)
  have hb := Int.gcd_eq_gcd_ab A B
  have hgpos : (0 : Int) < (Int.gcd A B : Int) := by omega
  refine ⟨Int.gcd A B, α, β, -(Int.gcdB A B), Int.gcdA A B, hgpos, hα, hβ, ?_⟩
  have e : (Int.gcd A B : Int) * (Int.gcdA A B * α + Int.gcdB A B * β) = (Int.gcd A B : Int) * 1 := by
    have : (Int.gcd A B : Int) = A * Int.gcdA A B + B * Int.gcdB A B := hb
    linear_combination (-Int.gcdA A B) * hα - Int.gcdB A B * hβ - this
  have := mul_left_cancel₀ hgpos.ne' e
  linarith

/-! ### The coefficient box -/

lemma coeff_bound (a b : V4) (α β : Int) :
    α * α * (dot a a * dot b b - dot a b * dot a b) ≤
      dot (V4.add' (V4.smul α a) (V4.smul β b)) (V4.add' (V4.smul α a) (V4.smul β b)) * dot b b := by
  have key : dot (V4.add' (V4.smul α a) (V4.smul β b)) (V4.add' (V4.smul α a) (V4.smul β b)) * dot b b
      - dot (V4.add' (V4.smul α a) (V4.smul β b)) b * dot (V4.add' (V4.smul α a) (V4.smul β b)) b
      = α * α * (dot a a * dot b b - dot a b * dot a b) := by
    simp only [dot, V4.add', V4.smul]; ring
  nlinarith [mul_self_nonneg (dot (V4.add' (V4.smul α a) (V4.smul β b)) b)]

/-! ### Parallel vectors -/

def parallel (u v : V4) : Bool :=
  u.a * v.b == u.b * v.a && u.a * v.c == u.c * v.a && u.a * v.d == u.d * v.a &&
  u.b * v.c == u.c * v.b && u.b * v.d == u.d * v.b && u.c * v.d == u.d * v.c

lemma parallel_spec {u v : V4} (h : parallel u v = true) (hv : v ≠ ⟨0, 0, 0, 0⟩) :
    ∃ c : ℝ, u.toE = c • v.toE := by
  simp only [parallel, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hv' : v.a ≠ 0 ∨ v.b ≠ 0 ∨ v.c ≠ 0 ∨ v.d ≠ 0 := by
    by_contra hc; push Not at hc; apply hv; cases v; simp_all
  rcases hv' with h0 | h0 | h0 | h0
  · refine ⟨(u.a : ℝ) / v.a, ?_⟩
    have hR : (v.a : ℝ) ≠ 0 := by exact_mod_cast h0
    ext i; fin_cases i <;> simp [V4.toE] <;> field_simp
    · have := congrArg (fun x : Int => (x : ℝ)) h1; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h2; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h3; push_cast at this; linarith
  · refine ⟨(u.b : ℝ) / v.b, ?_⟩
    have hR : (v.b : ℝ) ≠ 0 := by exact_mod_cast h0
    ext i; fin_cases i <;> simp [V4.toE] <;> field_simp
    · have := congrArg (fun x : Int => (x : ℝ)) h1; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h4; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h5; push_cast at this; linarith
  · refine ⟨(u.c : ℝ) / v.c, ?_⟩
    have hR : (v.c : ℝ) ≠ 0 := by exact_mod_cast h0
    ext i; fin_cases i <;> simp [V4.toE] <;> field_simp
    · have := congrArg (fun x : Int => (x : ℝ)) h2; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h4; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h6; push_cast at this; linarith
  · refine ⟨(u.d : ℝ) / v.d, ?_⟩
    have hR : (v.d : ℝ) ≠ 0 := by exact_mod_cast h0
    ext i; fin_cases i <;> simp [V4.toE] <;> field_simp
    · have := congrArg (fun x : Int => (x : ℝ)) h3; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h5; push_cast at this; linarith
    · have := congrArg (fun x : Int => (x : ℝ)) h6; push_cast at this; linarith

end

end Horizon.D4
