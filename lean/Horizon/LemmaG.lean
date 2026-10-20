/-
  Lemma G (the "large enough" step of Section 4.5 of the paper), the integer half.

  Lemma G bounds `μ_p` for a direction `p` by what happens along a normal `n ⊥ p`:
      `μ_p ≤ √((G_n/2)² + (|n|/(2|p|))²)`,
  and it is the piece of layer 4 with no analogue in the unequal-radius development, where
  the bound of `Hermite.lean` over FCC reaches every primitive `p` with `pp ≥ 3` and no cap on `|p|` is
  needed.

  The proof factors into two algebraic facts and a Bezout step.  This file
  proves the two algebraic facts.  Both are statements about integers only -- no reals, no
  lattices, no covolume -- which is what makes them cheap.

  (a) THE ORTHOGONAL SPLITTING.  With `w = p × n` and `n ⊥ p`, the vectors `n` and `w` are
      orthogonal, both orthogonal to `p`, and `|w|² = pp·nn`.  The last is Lagrange's identity
      specialised to `⟪p,n⟫ = 0`.  So `p^⊥ = span(n) ⊕ span(w)` orthogonally, and the two
      displacements in Lemma G's proof are perpendicular -- which is what lets Pythagoras finish.

  (b) THE SPACING.  For `x ∈ ℤ³` with `⟪x,n⟫ = 0`, the `w`-component of `π_p x` is
      `det(x,p,n)/|w|`, and `nn` divides `det(x,p,n)` whenever `x` and `p` both lie in `n^⊥`.
      Hence the spacing along the line is `nn/|w| = |n|/|p|`, as claimed, reached without
      ever mentioning a quotient lattice.
-/
import Horizon.Reduction

namespace Horizon

/-- `p × n`, as an integer vector. -/
def crossP (p n : V3) : V3 :=
  ⟨p.y * n.z - p.z * n.y, p.z * n.x - p.x * n.z, p.x * n.y - p.y * n.x⟩

/-! ### (a) the orthogonal splitting -/

theorem cross_perp_left (p n : V3) : dot (crossP p n) p = 0 := by
  simp [crossP, dot]; ring

theorem cross_perp_right (p n : V3) : dot (crossP p n) n = 0 := by
  simp [crossP, dot]; ring

/-- **Lagrange's identity**, specialised: when `n ⊥ p`, `|p × n|² = |p|²·|n|²`. -/
theorem cross_sq (p n : V3) (h : dot p n = 0) :
    dot (crossP p n) (crossP p n) = dot p p * dot n n := by
  simp [crossP, dot] at h ⊢
  nlinarith [h, sq_nonneg (p.x * n.x + p.y * n.y + p.z * n.z)]

/-- `n` and `p × n` are orthogonal, so together they split `p^⊥`. -/
theorem n_perp_cross (p n : V3) : dot n (crossP p n) = 0 := by
  simp [crossP, dot]; ring

/-! ### (b) the spacing -/

/-- `det(x, p, n) = ⟪x, p × n⟫`: the `w`-component of `π_p x`, before dividing by `|w|`. -/
theorem det_eq_dot_cross (x p n : V3) : det3 x p n = dot x (crossP p n) := by
  simp [det3, crossP, dot]; ring

/-! ### (b) the divisibility

`det(x,p,n) = ⟪x × p, n⟫`, and when `x` and `p` are both orthogonal to `n` the vector `x × p` is
parallel to `n`.  Primitivity of `n` then forces `x × p = k·n` for an *integer* `k`, whence
`det(x,p,n) = k·nn`.  No quotient lattice, no covolume. -/

/-- The vector triple product, componentwise: `(x × p) × n = p⟪x,n⟫ - x⟪p,n⟫`.  A polynomial
identity in nine integers. -/
theorem cross_cross (x p n : V3) :
    crossP (crossP x p) n =
      ⟨p.x * dot x n - x.x * dot p n, p.y * dot x n - x.y * dot p n,
       p.z * dot x n - x.z * dot p n⟩ := by
  simp only [crossP, dot, V3.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Hence it vanishes when both pairings do. -/
theorem cross_cross_eq_zero (x p n : V3) (hx : dot x n = 0) (hp : dot p n = 0) :
    crossP (crossP x p) n = ⟨0, 0, 0⟩ := by
  rw [cross_cross, hx, hp]; simp

/-- A vector parallel to a primitive `n` is an integer multiple of it.  Bezout: from
`gcd(n) = 1` pick `c` with `⟪c,n⟫ = 1`; then `k = ⟪c,u⟫` works. -/
theorem eq_smul_of_cross_zero {u n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (h : crossP u n = ⟨0, 0, 0⟩) : ∃ k : Int, u = ⟨k * n.x, k * n.y, k * n.z⟩ := by
  obtain ⟨c, hc⟩ := exists_dot_eq n hprim 1
  -- the three cross-product components say u.i * n.j = u.j * n.i
  have e1 : u.y * n.z - u.z * n.y = 0 := by simpa [crossP] using congrArg V3.x h
  have e2 : u.z * n.x - u.x * n.z = 0 := by simpa [crossP] using congrArg V3.y h
  have e3 : u.x * n.y - u.y * n.x = 0 := by simpa [crossP] using congrArg V3.z h
  refine ⟨dot c u, ?_⟩
  obtain ⟨ux, uy, uz⟩ := u
  simp only [dot] at hc e1 e2 e3 ⊢
  -- u = u·(c·n) and the three cross relations move each n-index onto the same coordinate
  simp only [V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-ux) * hc + (-c.z) * e2 + c.y * e3
  · linear_combination (-uy) * hc + (-c.x) * e3 + c.z * e1
  · linear_combination (-uz) * hc + c.x * e2 + (-c.y) * e1

/-- **`nn` divides `det(x,p,n)`** when `x`, `p` are orthogonal to a primitive `n`.  This is the
spacing fact of Lemma G: the `w`-component of `π_p` on `ℤ³ ∩ n^⊥` lands in `(nn/|w|)·ℤ`, and
`nn/|w| = |n|/|p|`. -/
theorem nn_dvd_det {x p n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (hx : dot x n = 0) (hp : dot p n = 0) : dot n n ∣ det3 x p n := by
  obtain ⟨k, hk⟩ := eq_smul_of_cross_zero hprim (cross_cross_eq_zero x p n hx hp)
  refine ⟨k, ?_⟩
  have : det3 x p n = dot (crossP x p) n := by simp [det3, crossP, dot]; ring
  rw [this, hk]
  simp [dot]; ring

#print axioms cross_sq
#print axioms nn_dvd_det

end Horizon