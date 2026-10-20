/-
  Lemma G as a blocking statement: the branch of the trichotomy the Babai bound cannot reach.

  `ShortZ3.line_meets_of_short_Z3` covers a direction `p` by rounding in a basis of `π_p(ℤ³)`
  alone.  That is a statement about the LATTICE, and for `p` with a short normal it is false at
  this radius: with `A = λ₁(ℤ³ ∩ p^⊥)² ≤ 101` the Babai quantity `A/pp + 1/A` is bounded below by
  `1/A ≥ 1/101 = 0.0099`, and the budget `4r² = 0.023` leaves the `A/pp` term at most `0.0132`,
  i.e. `pp ≥ 76·A` — which the index set's cap `pp > 45·A` does not supply.  The gap is real, not
  an artefact: what closes it is that the 320 CENTRES are far denser along `n` than `ℤ³` is.

  So this file replaces the lattice spacing `1/|n|` by the configuration's gap `G_n`.  The
  displacement to a centre is split along `n` and along `w = p × n`:

    * across the lines: the density hypothesis puts the `n`-component within `α/|n|`;
    * along a line: translating by `k·(c × n)`, which is orthogonal to `n` and pairs with `w` to
      `k·nn`, moves in steps of `nn/|w| = |n|/|p|`, so rounding costs at most `|n|/(2|p|)`.

  The two are orthogonal, so the costs add in squares.  The whole content is one scalar identity
  --- Parseval in the orthogonal pair `(n, w)` --- and one Bezout step.
-/
import Horizon.LemmaGFull
import Horizon.PlanarGen

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-- **Parseval in `p^⊥`.**  For `y ⊥ p` and `n ⊥ p`, the squared length of `y` splits over the
orthogonal pair `(n, p × n)`.  Stated cleared of denominators, so it is one polynomial identity
in nine variables modulo the two constraints. -/
theorem parseval_perp (y : E) (p n : V3) (hyp : ⟪y, p.toE⟫ = 0) (hpn : dot p n = 0) :
    ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ) * ‖y‖ ^ 2
      = ((dot p p : Int) : ℝ) * ⟪y, n.toE⟫ ^ 2 + ⟪y, (crossP p n).toE⟫ ^ 2 := by
  have hnorm : ‖y‖ ^ 2 = ⟪y, y⟫ := (real_inner_self_eq_norm_sq y).symm
  have hpnR : ((dot p n : Int) : ℝ) = 0 := by exact_mod_cast hpn
  rw [hnorm]
  simp only [V3.toE, crossP, dot, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial] at hyp hpnR ⊢
  push_cast at hyp hpnR ⊢
  linear_combination
    (((n.x : ℝ) * (n.x : ℝ) + (n.y : ℝ) * (n.y : ℝ) + (n.z : ℝ) * (n.z : ℝ)) *
        (y 0 * (p.x : ℝ) + y 1 * (p.y : ℝ) + y 2 * (p.z : ℝ)) -
      2 * (y 0 * (n.x : ℝ) + y 1 * (n.y : ℝ) + y 2 * (n.z : ℝ)) *
        ((p.x : ℝ) * (n.x : ℝ) + (p.y : ℝ) * (n.y : ℝ) + (p.z : ℝ) * (n.z : ℝ))) * hyp +
    ((y 0 * y 0 + y 1 * y 1 + y 2 * y 2) *
      ((p.x : ℝ) * (n.x : ℝ) + (p.y : ℝ) * (n.y : ℝ) + (p.z : ℝ) * (n.z : ℝ))) * hpnR

theorem ne_zero_of_prim {n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1) :
    n ≠ ⟨0, 0, 0⟩ := by
  intro h
  rw [h] at hprim
  simp [Int.gcd] at hprim

theorem dot_pos_of_ne {n : V3} (h : n ≠ ⟨0, 0, 0⟩) : 0 < dot n n := by
  rcases (dot_self_nonneg n).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply h
    obtain ⟨x, y, z⟩ := n
    simp only [dot] at h1
    have hx : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hy : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hz : z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    simp [hx, hy, hz]

/-- Binet–Cauchy: `⟪c × n, p × n⟫ = ⟪c,p⟫⟪n,n⟫ − ⟪c,n⟫⟪n,p⟫`.  A polynomial identity. -/
theorem cross_dot_cross (c n p : V3) :
    dot (crossP c n) (crossP p n) = dot c p * dot n n - dot c n * dot n p := by
  simp only [crossP, dot]; ring

/-- **Lemma G, as a blocking statement.**  A direction `p` with a normal `n` along which the
configuration is `α`-dense is blocked as soon as `α²/nn + nn/(4pp) < r²`. -/
theorem line_meets_of_lemmaG {Dn : Int} {Bs : List Ball} {rr : ℝ}
    (hrad : ∀ b ∈ Bs, (b.rn : ℝ) / b.rd = rr)
    {p n : V3} (hp0 : p ≠ ⟨0, 0, 0⟩)
    (hpprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hn0 : n ≠ ⟨0, 0, 0⟩) (hperp : dot p n = 0)
    (hrr : 0 < rr) (α : ℝ) (hα : 0 ≤ α)
    (hdens : ∀ s : ℝ, ∃ bl ∈ Bs, ∃ N₀ : V3,
      |s - ⟪(Dn : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| ≤ α)
    (hbudget : α ^ 2 / ((dot n n : Int) : ℝ)
        + ((dot n n : Int) : ℝ) / (4 * ((dot p p : Int) : ℝ)) < rr ^ 2)
    (q : E) :
    ∃ b ∈ Config Dn Bs, ∃ t : ℝ, dist (q + t • p.toE) b.1 < b.2 := by
  have hppZ : (0:ℤ) < dot p p := dot_pos_of_ne hp0
  have hnnZ : (0:ℤ) < dot n n := dot_pos_of_ne hn0
  have hpp : (0:ℝ) < ((dot p p : Int) : ℝ) := by exact_mod_cast hppZ
  have hnn : (0:ℝ) < ((dot n n : Int) : ℝ) := by exact_mod_cast hnnZ
  have hpE : ⟪p.toE, p.toE⟫ ≠ 0 := by rw [inner_toE]; exact ne_of_gt hpp
  -- the density hypothesis picks the ball and the translate across the lines
  obtain ⟨bl, hbl, N₀, hlt⟩ := hdens ⟪q, n.toE⟫
  set z₀ : E := (Dn : ℝ)⁻¹ • bl.c.toE + N₀.toE with hz₀
  -- Bezout: a lattice vector orthogonal to `n` pairing with `w` to exactly `nn`
  obtain ⟨c, hc⟩ := exists_dot_eq p hpprim 1
  set x : V3 := crossP c n with hx
  have hxn : dot x n = 0 := cross_perp_right c n
  have hxw : dot x (crossP p n) = dot n n := by
    rw [hx, cross_dot_cross]
    have hnp : dot n p = 0 := by rw [dot_comm]; exact hperp
    rw [hnp, hc]
    ring
  -- round along `w`
  set w : V3 := crossP p n with hw
  set k : ℤ := round (⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ)) with hk
  set N₁ : V3 := V3.zsmul k x with hN₁
  set z : E := z₀ + N₁.toE with hz
  -- the two components of the displacement
  have hwp : ⟪w.toE, p.toE⟫ = 0 := by rw [inner_toE]; exact_mod_cast cross_perp_left p n
  have hnpE : ⟪n.toE, p.toE⟫ = 0 := by
    rw [inner_toE]; exact_mod_cast (by rw [dot_comm]; exact hperp : dot n p = 0)
  set y : E := projP p.toE (q - z) with hy
  have hyp : ⟪y, p.toE⟫ = 0 := by
    rw [hy, real_inner_comm]; exact inner_projP_left p.toE (q - z)
  have hyn : ⟪y, n.toE⟫ = ⟪q - z, n.toE⟫ := by rw [hy]; exact inner_projP_right hnpE
  have hyw : ⟪y, w.toE⟫ = ⟪q - z, w.toE⟫ := by rw [hy]; exact inner_projP_right hwp
  -- across the lines: the `n` pairing is untouched by the translate
  have hn_comp : ⟪q - z, n.toE⟫ = ⟪q, n.toE⟫ - ⟪z₀, n.toE⟫ := by
    have hN₁n : ⟪N₁.toE, n.toE⟫ = 0 := by
      rw [inner_toE]
      have : dot N₁ n = 0 := by
        simp only [hN₁, V3.zsmul, dot] at hxn ⊢
        linear_combination k * hxn
      rw [this]; norm_num
    rw [hz, inner_sub_left, inner_add_left, hN₁n]
    ring
  have hn_bound : |⟪y, n.toE⟫| ≤ α := by rw [hyn, hn_comp]; exact hlt
  -- along a line: the translate moves by exactly `k·nn`
  have hw_comp : ⟪q - z, w.toE⟫ = ⟪q - z₀, w.toE⟫ - (k : ℝ) * ((dot n n : Int) : ℝ) := by
    have hN₁w : ⟪N₁.toE, w.toE⟫ = (k : ℝ) * ((dot n n : Int) : ℝ) := by
      rw [inner_toE]
      have : dot N₁ w = k * dot n n := by
        simp only [hw] at hxw ⊢
        simp only [hN₁, V3.zsmul, dot] at hxw ⊢
        linear_combination k * hxw
      rw [this]; push_cast; ring
    rw [hz, show q - (z₀ + N₁.toE) = (q - z₀) - N₁.toE from by abel, inner_sub_left, hN₁w]
  have hw_bound : |⟪y, w.toE⟫| ≤ ((dot n n : Int) : ℝ) / 2 := by
    rw [hyw, hw_comp, hk]
    have h := abs_sub_round (⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ))
    have hrw : ⟪q - z₀, w.toE⟫
        - ((round (⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ)) : ℤ) : ℝ) * ((dot n n : Int) : ℝ)
        = (⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ)
            - ((round (⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ)) : ℤ) : ℝ))
          * ((dot n n : Int) : ℝ) := by
      field_simp
    rw [hrw, abs_mul, abs_of_pos hnn]
    have : |⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ)
        - ((round (⟪q - z₀, w.toE⟫ / ((dot n n : Int) : ℝ)) : ℤ) : ℝ)| ≤ 1 / 2 := by
      simpa using h
    nlinarith [this, hnn]
  -- Parseval, then the budget
  have hpar := parseval_perp y p n hyp hperp
  have h1 : ⟪y, n.toE⟫ ^ 2 ≤ α ^ 2 := by
    nlinarith [hn_bound, abs_nonneg ⟪y, n.toE⟫, sq_abs ⟪y, n.toE⟫, hα]
  have h2 : ⟪y, w.toE⟫ ^ 2 ≤ ((dot n n : Int) : ℝ) ^ 2 / 4 := by
    nlinarith [hw_bound, abs_nonneg ⟪y, w.toE⟫, sq_abs ⟪y, w.toE⟫, hnn]
  have hbmul : ((dot p p : Int) : ℝ) * α ^ 2 + ((dot n n : Int) : ℝ) ^ 2 / 4
      < ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ) * rr ^ 2 := by
    have h := mul_lt_mul_of_pos_left hbudget (mul_pos hpp hnn)
    have hl : ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ)
          * (α ^ 2 / ((dot n n : Int) : ℝ)
             + ((dot n n : Int) : ℝ) / (4 * ((dot p p : Int) : ℝ)))
        = ((dot p p : Int) : ℝ) * α ^ 2 + ((dot n n : Int) : ℝ) ^ 2 / 4 := by
      field_simp
    rw [hl] at h
    exact h
  have hle : ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ) * ‖y‖ ^ 2
      < ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ) * rr ^ 2 := by
    rw [hpar]
    nlinarith [h1, h2, hpp, hbmul]
  have hsq : ‖y‖ ^ 2 < rr ^ 2 := by
    have hmul : (0:ℝ) < ((dot p p : Int) : ℝ) * ((dot n n : Int) : ℝ) := mul_pos hpp hnn
    nlinarith [hle, hmul]
  have hylt : ‖y‖ < rr := lt_of_pow_lt_pow_left₀ 2 hrr.le hsq
  obtain ⟨hrn, -⟩ : (bl.rn : ℝ) / bl.rd = rr ∧ True := ⟨hrad bl hbl, trivial⟩
  refine ⟨(z, (bl.rn : ℝ) / bl.rd), ⟨bl, hbl, V3.add N₀ N₁, ?_⟩, ?_⟩
  · simp only [hz, hz₀, toE_add, Prod.mk.injEq]
    exact ⟨by abel, trivial⟩
  · exact (line_meets_ball_iff hpE q z _).2 (by rw [hrn]; exact hylt)

end

end Horizon
