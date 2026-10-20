/-
  `CoversLines Deq ballsEq`, in full: the second of the three hypotheses `every_line_blocked_Z3`
  needs, discharged at the equal-radius configuration.

  Three regimes, joined here:

    * `n` not primitive — divide by the gcd; both sides of the inequality scale by `g`;
    * `n` primitive with `|n|² ≥ 45` — `CoverEq.coverLine_of_large`: one ball, integer translates,
      and `1/2 < r|n|`;
    * `n` primitive with `|n|² ≤ 44` — the density table.  `NormalsEq.mem_denseNormals` says the
      table has a row for `n` (or for `−n`, and the two statements differ only by `s ↦ −s`), and
      `CoverEqFull.dist_to_height` turns that row into the real bound.

  The arithmetic was already certified by `dense_ok`; nothing here can fail numerically.
-/
import Horizon.CoversEq
import Horizon.NormalsEq
import Horizon.LemmaGMeet

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

/-! ### coordinates of a short normal -/

theorem abs_le_ten {a : Int} (h : a * a ≤ 101) : -10 ≤ a ∧ a ≤ 10 := by
  constructor
  · by_contra hc
    have h7 : a ≤ -11 := by omega
    nlinarith
  · by_contra hc
    have h7 : 11 ≤ a := by omega
    nlinarith

theorem coord_bound {n : V3} (h : dot n n ≤ 101) :
    (-10 ≤ n.x ∧ n.x ≤ 10) ∧ (-10 ≤ n.y ∧ n.y ≤ 10) ∧ (-10 ≤ n.z ∧ n.z ≤ 10) := by
  simp only [dot] at h
  exact ⟨abs_le_ten (by nlinarith [mul_self_nonneg n.y, mul_self_nonneg n.z]),
    abs_le_ten (by nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.z]),
    abs_le_ten (by nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.y])⟩

/-- **Every short primitive normal is a row of the table.** -/
theorem mem_denseNormals {n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (hle : dot n n ≤ 101) (hcanon : canonV n = true) : n ∈ denseNormals := by
  rw [← normGen_eq]
  refine List.mem_filter.2 ⟨mem_boxV (coord_bound hle).1 (coord_bound hle).2.1
    (coord_bound hle).2.2, ?_⟩
  have hp : isPrim n = true := by
    simp only [isPrim, beq_iff_eq]
    omega
  simp only [normPred, hp, hcanon, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
  exact hle

/-- One of `n`, `−n` has its first nonzero coordinate positive. -/
theorem canon_or_neg {n : V3} (hn : n ≠ ⟨0, 0, 0⟩) :
    canonV n = true ∨ canonV (V3.neg n) = true := by
  obtain ⟨x, y, z⟩ := n
  have hn' : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
    intro h; exact hn (by simp [h.1, h.2.1, h.2.2])
  unfold canonV V3.neg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem prim_neg {n : V3} (h : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1) :
    (Int.gcd (Int.gcd (V3.neg n).x (V3.neg n).y : ℤ) (V3.neg n).z : ℤ) = 1 := by
  simpa [V3.neg, Int.gcd, Int.natAbs_neg] using h

/-! ### the table, row by row -/

/-- Every row of the flattened table passes the density check. -/
theorem denseFor_of_mem {row : V3 × Int × List (Nat × Int)} (h : row ∈ denseRows) :
    denseFor row = true := by
  have hall := dense_ok
  rw [List.all_eq_true] at hall
  obtain ⟨ch, hch, hrow⟩ := List.mem_flatten.1 h
  exact List.all_eq_true.1 (hall ch hch) row hrow

/-- Reading one residue out of a row. -/
theorem denseAt_of_mem {n : V3} {dmax : Int} {tab : List (Nat × Int)}
    (h : (n, dmax, tab) ∈ denseRows) {k : Nat} (hk : k < tab.length) :
    denseAt n dmax k tab[k] = true := by
  have hfor := denseFor_of_mem h
  simp only [denseFor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
  have hz : (k, tab[k]) ∈ List.zip (List.range tab.length) tab := by
    have hlen : (List.zip (List.range tab.length) tab).length = tab.length := by
      simp [List.length_zip]
    have := List.getElem_mem (l := List.zip (List.range tab.length) tab) (n := k)
      (by rw [hlen]; exact hk)
    rwa [List.getElem_zip, List.getElem_range] at this
  exact List.all_eq_true.1 hfor.1.1.1 _ hz

/-- The `k = 2` hypothesis, per normal: `α < r|n|`. -/
theorem capOk_of_mem {n : V3} {dmax : Int} {tab : List (Nat × Int)}
    (h : (n, dmax, tab) ∈ denseRows) :
    (2 * dmax + 1) * (2 * dmax + 1) * 100000000 < 207389160000 * dot n n ∧ 0 ≤ dmax := by
  have hfor := denseFor_of_mem h
  simp only [denseFor, capOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
  exact ⟨hfor.2, hfor.1.2⟩

/-- The length of a row is `D`. -/
theorem denseLen_of_mem {n : V3} {dmax : Int} {tab : List (Nat × Int)}
    (h : (n, dmax, tab) ∈ denseRows) : tab.length = 300 := by
  have hfor := denseFor_of_mem h
  simp only [denseFor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
  simpa [Deq] using hfor.1.1.2

set_option maxRecDepth 40000 in
/-- Every ball of the configuration has the table's common radius. -/
theorem ballsEq_rad : ∀ b ∈ ballsEq, b.rn = 759 ∧ b.rd = 10000 := by decide

/-! ### the archimedean step -/

/-- **The table covers one short normal**, with the sharp constant `α = (2·dmax+1)/600`.

This is the bound Lemma G needs: the weaker `α < r|n|` it implies is enough for the planar
branch, but the Lemma-G budget spends the difference between `α` and `r|n|` on the `w`-direction,
so the constant may not be relaxed here. -/
theorem cover_short_alpha {n : V3} {dmax : Int} {tab : List (Nat × Int)}
    (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (h : (n, dmax, tab) ∈ denseRows) (s : ℝ) :
    ∃ bl ∈ ballsEq, ∃ N₀ : V3,
      |s - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| ≤ ((2 * dmax + 1 : Int) : ℝ) / 600 := by
  have hDeq : (Deq : ℝ) = 300 := by norm_num [Deq]
  have hD : (0:ℝ) < (Deq : ℝ) := by rw [hDeq]; norm_num
  have hK := round_close s hD
  set K : Int := round (s * (Deq : ℝ)) with hKdef
  set k : Int := ((K % 300) + 300) % 300 with hkdef
  have hk0 : 0 ≤ k := by omega
  have hk300 : k < 300 := by omega
  obtain ⟨q, hq⟩ : ∃ q : Int, K = k + q * 300 := ⟨(K - k) / 300, by omega⟩
  have hlen := denseLen_of_mem h
  have hkl : k.toNat < tab.length := by omega
  have hat := denseAt_of_mem h hkl
  set e : Nat × Int := tab[k.toNat] with he
  rcases hbo : ballsEq[e.1]? with _ | b
  · rw [denseAt, hbo] at hat; exact absurd hat (by simp)
  have hbmem : b ∈ ballsEq := List.mem_of_getElem? hbo
  rw [denseAt, hbo] at hat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hat
  set d : Int := (k.toNat : Int) - dot b.c n + e.2 * Deq with hd
  obtain ⟨N₀, hN₀⟩ := exists_dot_eq n hprim (q - e.2)
  have hbound := dist_to_height (b := b) (m := e.2) (q := q) (K := K) hK hD N₀ hN₀
  have hnum : ((K - q * Deq : Int) : ℝ) - (dot b.c n : ℝ) + (e.2 : ℝ) * Deq = (d : ℝ) := by
    have hKq : K - q * Deq = (k.toNat : Int) := by simp only [Deq]; omega
    rw [hKq, hd]
    push_cast [Deq]
    ring
  rw [hnum] at hbound
  have hdle : |d| ≤ dmax := by
    have h1 := hat.1
    have h2 := hat.2
    rcases lt_or_ge d 0 with hs | hs
    · rw [abs_of_neg hs]; linarith [h2]
    · rw [abs_of_nonneg hs]; linarith [h1]
  have hdabs : |(d : ℝ)| = ((|d| : Int) : ℝ) := by simp [Int.cast_abs]
  have hdleR : ((|d| : Int) : ℝ) ≤ ((dmax : Int) : ℝ) := by exact_mod_cast hdle
  refine ⟨b, hbmem, N₀, le_trans hbound ?_⟩
  rw [hdabs, hDeq]
  push_cast
  linarith

/-- The bound the planar branch consumes: `α < r|n|`, which is the normal's own `capOk`. -/
theorem cover_short {n : V3} {dmax : Int} {tab : List (Nat × Int)}
    (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (h : (n, dmax, tab) ∈ denseRows) (s : ℝ) :
    ∃ bl ∈ ballsEq, ∃ N₀ : V3,
      |s - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((759 : ℝ) / 10000) * ‖n.toE‖ := by
  obtain ⟨bl, hbl, N₀, hlt⟩ := cover_short_alpha hprim h s
  obtain ⟨hcap, hdmax0⟩ := capOk_of_mem h
  refine ⟨bl, hbl, N₀, lt_of_le_of_lt hlt ?_⟩
  have hne : n ≠ ⟨0, 0, 0⟩ := ne_zero_of_prim hprim
  have hNpos : (0:ℤ) < dot n n := dot_pos_of_ne hne
  have hnorm : ‖n.toE‖ ^ 2 = ((dot n n : Int) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_toE]
  have hnpos : (0:ℝ) < ‖n.toE‖ := by
    rcases (norm_nonneg n.toE).lt_or_eq with hc | hc
    · exact hc
    · exfalso
      rw [← hc] at hnorm
      have h0 : ((dot n n : Int) : ℝ) = 0 := by rw [← hnorm]; ring
      have : dot n n = 0 := by exact_mod_cast h0
      omega
  have hcapR : (2 * ((dmax : Int) : ℝ) + 1) * (2 * ((dmax : Int) : ℝ) + 1) * 100000000
      < 207389160000 * ((dot n n : Int) : ℝ) := by exact_mod_cast hcap
  have hd0R : (0:ℝ) ≤ ((dmax : Int) : ℝ) := by exact_mod_cast hdmax0
  have hA0 : (0:ℝ) ≤ ((2 * dmax + 1 : Int) : ℝ) / 600 := by push_cast; linarith
  have hB0 : 0 < ((759 : ℝ) / 10000) * ‖n.toE‖ := by positivity
  have hsq : (((2 * dmax + 1 : Int) : ℝ) / 600) ^ 2 < (((759 : ℝ) / 10000) * ‖n.toE‖) ^ 2 := by
    have hexp : (((759 : ℝ) / 10000) * ‖n.toE‖) ^ 2
        = ((759 : ℝ) / 10000) ^ 2 * ((dot n n : Int) : ℝ) := by rw [mul_pow, hnorm]
    rw [hexp]
    push_cast
    nlinarith [hcapR]
  nlinarith [hsq, hA0, hB0]

/-! ### the three regimes joined -/

set_option maxRecDepth 40000 in
theorem ballsEq_len : ballsEq.length = 320 := by decide

theorem ballsEq_ne_nil : ballsEq ≠ [] := by
  intro h
  have := ballsEq_len
  rw [h] at this
  simp at this

/-- The large-`|n|` regime, for a configuration with **no ball at the origin**.

`CoverEq.coverLine_of_large` rounds `s` to an integer and uses the ball at `0`; this
configuration has none (the RSA centres are generic).  Any ball does just as well: its
`ℤ³`-translates have heights `⟪c,n⟫/D + ℤ`, which is again `1`-dense, so round `s − ⟪c,n⟫/D`
instead of `s`. -/
theorem cover_large {n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (hbig : (10000 : ℝ) < 2 * 759 * ‖n.toE‖) (s : ℝ) :
    ∃ bl ∈ ballsEq, ∃ N₀ : V3,
      |s - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((759 : ℝ) / 10000) * ‖n.toE‖ := by
  obtain ⟨bl, hbl⟩ := List.exists_mem_of_ne_nil ballsEq ballsEq_ne_nil
  set c0 : ℝ := (dot bl.c n : ℝ) / (Deq : ℝ) with hc0
  obtain ⟨N₀, hN₀⟩ := exists_dot_eq n hprim (round (s - c0))
  refine ⟨bl, hbl, N₀, ?_⟩
  rw [inner_centreEq, hN₀, ← hc0]
  have h1 : |s - c0 - ((round (s - c0) : ℤ) : ℝ)| ≤ 1 / 2 := by
    simpa using abs_sub_round (s - c0)
  have h2 : (1 : ℝ) / 2 < (759 / 10000 : ℝ) * ‖n.toE‖ := by linarith
  calc |s - (c0 + ((round (s - c0) : ℤ) : ℝ))|
      = |s - c0 - ((round (s - c0) : ℤ) : ℝ)| := by ring_nf
    _ ≤ 1 / 2 := h1
    _ < ((759 : ℝ) / 10000) * ‖n.toE‖ := h2

/-- **Every primitive normal is covered.** -/
theorem cover_prim {n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1) (s : ℝ) :
    ∃ bl ∈ ballsEq, ∃ N₀ : V3,
      |s - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫| < ((759 : ℝ) / 10000) * ‖n.toE‖ := by
  have hnorm : ‖n.toE‖ ^ 2 = ((dot n n : Int) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_toE]
  by_cases hsmall : dot n n ≤ 44
  · -- the density table
    rcases canon_or_neg (ne_zero_of_prim hprim) with hc | hc
    · obtain ⟨row, hrow, hfst⟩ := List.mem_map.1 (mem_denseNormals hprim (by omega) hc)
      obtain ⟨n', dmax, tab⟩ := row
      simp only at hfst
      subst hfst
      exact cover_short hprim hrow s
    · have hprim' := prim_neg hprim
      have hsmall' : dot (V3.neg n) (V3.neg n) ≤ 101 := by
        simp only [V3.neg, dot] at hsmall ⊢; linarith
      obtain ⟨row, hrow, hfst⟩ := List.mem_map.1 (mem_denseNormals hprim' hsmall' hc)
      obtain ⟨n', dmax, tab⟩ := row
      simp only at hfst
      subst hfst
      obtain ⟨bl, hbl, N₀, hlt⟩ := cover_short hprim' hrow (-s)
      refine ⟨bl, hbl, N₀, ?_⟩
      rw [toE_neg, inner_neg_right, norm_neg] at hlt
      rw [show s - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫
        = -(-s - -⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n.toE⟫) from by ring, abs_neg]
      exact hlt
  · -- one ball plus the integer translates
    have h45 : 45 ≤ dot n n := by omega
    have hbig : (10000 : ℝ) < 2 * 759 * ‖n.toE‖ := by
      have h1 : (45 : ℝ) ≤ ‖n.toE‖ ^ 2 := by
        rw [hnorm]; exact_mod_cast h45
      nlinarith [norm_nonneg n.toE, h1]
    exact cover_large hprim hbig s

/-- **`CoversLines` at the equal-radius configuration.**  The last of the three hypotheses
`every_line_blocked_Z3` takes as input. -/
theorem coversLines_eq : CoversLines Deq ballsEq := by
  intro n hn s
  obtain ⟨n', g, hgpos, hx, hy, hz, hprim⟩ := exists_primitive n hn
  have hg0 : (0:ℝ) < (g : ℝ) := by exact_mod_cast hgpos
  have htoE : n.toE = (g : ℝ) • n'.toE := by
    ext i; fin_cases i <;> simp [V3.toE, hx, hy, hz] <;> push_cast <;> ring
  obtain ⟨bl, hbl, N₀, hlt⟩ := cover_prim hprim (s / g)
  refine ⟨bl, hbl, N₀, ?_⟩
  obtain ⟨hrn, hrd⟩ := ballsEq_rad bl hbl
  rw [hrn, hrd, htoE, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hg0]
  have hkey : |s / (g:ℝ) - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n'.toE⟫|
      < ((759 : ℝ) / 10000) * ‖n'.toE‖ := hlt
  have hexp : s - (g:ℝ) * ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n'.toE⟫
      = (g:ℝ) * (s / (g:ℝ) - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n'.toE⟫) := by
    field_simp
  rw [hexp, abs_mul, abs_of_pos hg0]
  push_cast
  nlinarith [hkey, hg0, abs_nonneg (s / (g:ℝ) - ⟪(Deq : ℝ)⁻¹ • bl.c.toE + N₀.toE, n'.toE⟫)]

#print axioms coversLines_eq

end

end Horizon
