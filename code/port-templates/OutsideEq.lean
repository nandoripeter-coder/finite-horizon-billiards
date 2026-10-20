/-
  `OutsideBlocked Deq ballsEq dirsFull`: the last of the three hypotheses.

  `ShortPairZ3.babai_or_short_normal` splits on `λ₁(ℤ³ ∩ p^⊥)`:

    * `λ₁² ≥ 102` — Theorem A′ over `ℤ³`.  The reduced pair's Babai quantity is below `4r²` and
      `ShortZ3.line_meets_of_short_Z3` finishes;
    * `λ₁² ≤ 101` — a short normal `m`.  Then `CompleteEq.listed_of_in_cap` says that if `p` were
      below `m`'s cap it would be listed; it is not, so `pp·Q > 9·10¹²·nn²`.  That inequality IS
      the Lemma-G budget `α²/nn + nn/(4pp) < r²`, cleared of denominators, and
      `LemmaGMeet.line_meets_of_lemmaG` finishes.

  The two branches are exhaustive and neither needs to know which one the other handles.
-/
import Horizon.CompleteEq
import Horizon.ShortPairZ3
import Horizon.OutsideZ3

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

theorem ballsEq_rad' : ∀ b ∈ ballsEq, (b.rn : ℝ) / b.rd = (759 : ℝ) / 10000 := by
  intro b hb
  obtain ⟨h1, h2⟩ := ballsEq_rad b hb
  rw [h1, h2]
  norm_num

set_option maxHeartbeats 1000000 in
/-- The Lemma-G branch, at one canonical short normal. -/
theorem lemmaG_branch {m : V3}
    (hmprim : (Int.gcd (Int.gcd m.x m.y : ℤ) m.z : ℤ) = 1)
    (hle : dot m m ≤ 101) (hcanon : canonV m = true)
    {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩)
    (hpprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hperp : dot p m = 0)
    (hmem : ¬ ∃ d ∈ dirsFull, d.p = p ∨ d.p = V3.neg p) (q : E) :
    ∃ b ∈ Config Deq ballsEq, ∃ t : ℝ, dist (q + t • p.toE) b.1 < b.2 := by
  obtain ⟨r, hr, hrn⟩ := mem_cRows hmprim hle hcanon
  have hcf := completeFor_of_mem hr
  simp only [completeFor, Bool.and_eq_true, decide_eq_true_eq] at hcf
  have hQ : 0 < r.Q := hcf.1.1.1.2
  have hd0 : 0 ≤ r.dmax := hcf.1.1.1.1.2
  -- `p` is not listed, so it is outside the cap
  have hout : r.capNum < dot p p * r.Q := by
    by_contra hh
    exact hmem (listed_of_in_cap hr (by rw [hrn]; exact hmprim) hp0 hpprim
      (by rw [hrn]; exact hperp) (not_lt.mp hh))
  -- the density row for the same normal, carrying the same `dmax`
  have hpair : (r.n, r.dmax) ∈ denseRows.map (fun row => (row.1, row.2.1)) := by
    rw [← cdmax_eq]
    exact List.mem_map_of_mem hr
  obtain ⟨row, hrow, hrow'⟩ := List.mem_map.1 hpair
  obtain ⟨n1, d1, tab⟩ := row
  simp only [Prod.mk.injEq] at hrow'
  have hrowmem : (m, r.dmax, tab) ∈ denseRows := by
    have : n1 = m := by rw [hrow'.1, hrn]
    have h2 : d1 = r.dmax := hrow'.2
    rwa [this, h2] at hrow
  -- the pieces Lemma G needs
  have hm0 : m ≠ ⟨0, 0, 0⟩ := ne_zero_of_prim hmprim
  have hnnZ : (0:ℤ) < dot m m := dot_pos_of_ne hm0
  have hppZ : (0:ℤ) < dot p p := dot_pos_of_ne hp0
  have hnn : (0:ℝ) < ((dot m m : Int) : ℝ) := by exact_mod_cast hnnZ
  have hpq : (0:ℝ) < ((dot p p : Int) : ℝ) := by exact_mod_cast hppZ
  have hQR : (0:ℝ) < ((r.Q : Int) : ℝ) := by exact_mod_cast hQ
  have houtR : ((r.capNum : Int) : ℝ) < ((dot p p : Int) : ℝ) * ((r.Q : Int) : ℝ) := by
    exact_mod_cast hout
  have hnneq : ((dot r.n r.n : Int) : ℝ) = ((dot m m : Int) : ℝ) := by rw [hrn]
  have hdR : (0:ℝ) ≤ ((r.dmax : Int) : ℝ) := by exact_mod_cast hd0
  refine line_meets_of_lemmaG ballsEq_rad' hp0 hpprim hm0 hperp (by norm_num)
    (((2 * r.dmax + 1 : Int) : ℝ) / 600) (by push_cast; linarith) ?_ ?_ q
  · intro s
    obtain ⟨bl, hbl, N₀, hlt⟩ := cover_short_alpha hmprim hrowmem s
    exact ⟨bl, hbl, N₀, hlt⟩
  · -- the budget IS the cap inequality
    have hQdef : ((r.Q : Int) : ℝ)
        = 207389160000 * ((dot m m : Int) : ℝ)
          - (2 * ((r.dmax : Int) : ℝ) + 1) * (2 * ((r.dmax : Int) : ℝ) + 1) * 100000000 := by
      simp only [CRow.Q]
      push_cast
      rw [hnneq]
    have hcapdef : ((r.capNum : Int) : ℝ)
        = 9000000000000 * ((dot m m : Int) : ℝ) * ((dot m m : Int) : ℝ) := by
      simp only [CRow.capNum]
      push_cast
      rw [hnneq]
    rw [hQdef, hcapdef] at houtR
    set D : ℝ := ((r.dmax : Int) : ℝ) with hDdef
    set N : ℝ := ((dot m m : Int) : ℝ) with hNdef
    set P : ℝ := ((dot p p : Int) : ℝ) with hPdef
    have hkey : (2 * D + 1) * (2 * D + 1) * 100000000 * P + 9000000000000 * N * N
        < 207389160000 * N * P := by nlinarith [houtR]
    have hcast : ((2 * r.dmax + 1 : Int) : ℝ) = 2 * D + 1 := by rw [hDdef]; push_cast; ring
    have he : (((2 * r.dmax + 1 : Int) : ℝ) / 600) ^ 2 / N + N / (4 * P)
        = ((2 * D + 1) * (2 * D + 1) * (4 * P) + 360000 * N * N) / (360000 * N * (4 * P)) := by
      rw [hcast]
      field_simp
      ring
    rw [he, div_lt_iff₀ (by positivity)]
    nlinarith [hkey, hnn, hpq]

set_option maxHeartbeats 1000000 in
/-- **The fourth branch, discharged.** -/
theorem outsideBlocked_eq : OutsideBlocked Deq ballsEq dirsFull := by
  intro p hp0 hprim hmem q
  rcases babai_or_short_normal hp0 hprim with ⟨u, v, hdet, hshort⟩ | ⟨n, hn0, hperp, hle⟩
  · obtain ⟨bl, hbl⟩ := List.exists_mem_of_ne_nil ballsEq ballsEq_ne_nil
    obtain ⟨h1, h2⟩ := ballsEq_rad bl hbl
    refine line_meets_of_short_Z3 (by decide) hbl (by rw [h1]; norm_num)
      (by rw [h2]; norm_num) hp0 hdet ?_ q
    rw [h1, h2]
    exact hshort
  · obtain ⟨n', g, hgpos, hx, hy, hz, hnprim⟩ := exists_primitive n hn0
    have hnn' : dot n n = g * g * dot n' n' := by
      simp only [dot, hx, hy, hz]; ring
    have hg1 : 1 ≤ g := hgpos
    have hle' : dot n' n' ≤ 101 := by
      have h0 : 0 ≤ dot n' n' := dot_self_nonneg n'
      nlinarith [hle, hnn', h0, hg1]
    have hperp' : dot p n' = 0 := by
      have : dot p n = g * dot p n' := by simp only [dot, hx, hy, hz]; ring
      rw [this] at hperp
      rcases mul_eq_zero.1 hperp with h | h
      · omega
      · exact h
    rcases canon_or_neg (ne_zero_of_prim hnprim) with hc | hc
    · exact lemmaG_branch hnprim hle' hc hp0 hprim hperp' hmem q
    · refine lemmaG_branch (prim_neg hnprim) ?_ hc hp0 hprim ?_ hmem q
      · simp only [V3.neg, dot] at hle' ⊢; linarith
      · simp only [V3.neg, dot] at hperp' ⊢; linarith

#print axioms outsideBlocked_eq

end

end Horizon
