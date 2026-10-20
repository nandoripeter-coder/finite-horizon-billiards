/-
  ENUMERATION COMPLETENESS, in the form the trichotomy uses: if `p` is primitive, orthogonal to a
  tabulated normal `n`, and below that normal's cap, then the certificate lists it.

  Three inputs meet here:

    * `SpanPlane.exists_combo` — `p = a·u + b·v` for integers `a, b`, because `u × v = ±n`;
    * `Reduced.three_A_sq_le` — a reduced basis cannot hide a short vector behind a large
      coefficient, so `|a| ≤ amax` and `|b| ≤ bmax`;
    * `CompleteData.complete_ok` — every cell of that box was checked, and every in-cap
      primitive direction it produced was found in `keyTree`, hence in `dirsFull`.

  Contrapositively: a primitive `p` the certificate does NOT list satisfies `pp·Q > 9·10¹²·nn²`,
  which is exactly the inequality the Lemma-G budget needs.
-/
import Horizon.SpanPlane
import Horizon.KeysFull
import Horizon.CompleteData
import Horizon.CoverAll

namespace Horizon

def cRows : List CRow := cRowChunks.flatten

theorem completeFor_of_mem {r : CRow} (h : r ∈ cRows) : completeFor r = true := by
  have hall := complete_ok
  rw [List.all_eq_true] at hall
  obtain ⟨ch, hch, hr⟩ := List.mem_flatten.1 h
  exact List.all_eq_true.1 (hall ch hch) r hr

set_option maxRecDepth 100000 in
/-- The completeness table and the density table carry the same normals, with the same `dmax`. -/
theorem cdmax_eq : cRows.map (fun r => (r.n, r.dmax))
    = denseRows.map (fun row => (row.1, row.2.1)) := by decide

theorem cNormals_eq : cRows.map CRow.n = denseNormals := by
  have h := congrArg (List.map Prod.fst) cdmax_eq
  simpa [List.map_map, Function.comp_def, denseNormals] using h

/-- Every short canonical primitive normal has a completeness row. -/
theorem mem_cRows {n : V3} (hprim : (Int.gcd (Int.gcd n.x n.y : ℤ) n.z : ℤ) = 1)
    (hle : dot n n ≤ 101) (hcanon : canonV n = true) : ∃ r ∈ cRows, r.n = n := by
  have hm : n ∈ cRows.map CRow.n := by
    rw [cNormals_eq]; exact mem_denseNormals hprim hle hcanon
  obtain ⟨r, hr, hrn⟩ := List.mem_map.1 hm
  exact ⟨r, hr, hrn⟩

set_option maxRecDepth 100000 in
/-- The emitted coefficient ranges are non-negative.

Without this the box check could be vacuous: `irange m` is EMPTY for `m < 0`, so a negative
`amax` would make `completeFor` true while enumerating nothing, and `rangeOk` does not exclude it
(it only constrains `(amax+1)²`).  A cheap `decide` over the 1813 rows -- no box enumeration --
closes the hole. -/
theorem ranges_nonneg :
    cRows.all (fun r => decide (0 ≤ r.amax) && decide (0 ≤ r.bmax)) = true := by decide

theorem mem_irange {m a : Int} (h1 : -m ≤ a) (h2 : a ≤ m) : a ∈ irange m := by
  have hlt : (a + m).toNat < (2 * m + 1).toNat := by omega
  have heq : ((a + m).toNat : Int) - m = a := by omega
  exact List.mem_map.2 ⟨(a + m).toNat, List.mem_range.2 hlt, heq⟩

theorem dot_neg_self (p : V3) : dot (V3.neg p) (V3.neg p) = dot p p := by
  simp only [V3.neg, dot]; ring

theorem combo_neg (u v : V3) (a b : Int) :
    combo u v (-a) (-b) = V3.neg (combo u v a b) := by
  simp only [combo, V3.neg, V3.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

set_option maxHeartbeats 1000000 in
/-- **Nothing below the cap is missing.** -/
theorem listed_of_in_cap {r : CRow} (hr : r ∈ cRows)
    (hnprim : (Int.gcd (Int.gcd r.n.x r.n.y : ℤ) r.n.z : ℤ) = 1)
    {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩)
    (hpprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hperp : dot p r.n = 0) (hcap : dot p p * r.Q ≤ r.capNum) :
    ∃ d ∈ dirsFull, d.p = p ∨ d.p = V3.neg p := by
  obtain ⟨hamax, hbmax⟩ : 0 ≤ r.amax ∧ 0 ≤ r.bmax := by
    have := List.all_eq_true.1 ranges_nonneg r hr
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hcf := completeFor_of_mem hr
  simp only [completeFor, CRow.basisOk, rangeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hcf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hcross⟩, hB1⟩, hB2⟩, hAC⟩, -⟩, hQ⟩, hra⟩, hrb⟩, hbox⟩ := hcf
  -- `u ≠ 0`, else `u × v = 0` and `n = 0`
  have hn0 : r.n ≠ ⟨0, 0, 0⟩ := ne_zero_of_prim hnprim
  have hcz : crossI r.u r.v = ⟨0, 0, 0⟩ → r.n = ⟨0, 0, 0⟩ := by
    intro h0
    rcases hcross with hc | hc
    · rw [← hc, h0]
    · have e : (⟨0, 0, 0⟩ : V3) = ⟨-r.n.x, -r.n.y, -r.n.z⟩ := by rw [← h0, hc]
      have e1 : (0 : Int) = -r.n.x := congrArg V3.x e
      have e2 : (0 : Int) = -r.n.y := congrArg V3.y e
      have e3 : (0 : Int) = -r.n.z := congrArg V3.z e
      have hx : r.n.x = 0 := by omega
      have hy : r.n.y = 0 := by omega
      have hz : r.n.z = 0 := by omega
      have heta : r.n = ⟨r.n.x, r.n.y, r.n.z⟩ := rfl
      rw [heta, hx, hy, hz]
  have hu0 : r.u ≠ ⟨0, 0, 0⟩ := fun h => hn0 (hcz (by rw [h]; simp [crossI]))
  have hv0 : r.v ≠ ⟨0, 0, 0⟩ := fun h => hn0 (hcz (by rw [h]; simp [crossI]))
  have hA : 0 < dot r.u r.u := dot_pos_of_ne hu0
  have hC : 0 < dot r.v r.v := dot_pos_of_ne hv0
  -- the coefficients
  obtain ⟨a, b, hab⟩ := exists_combo hnprim hu hv hperp hcross
  have hpp : dot p p = qform2 (dot r.u r.u) (dot r.u r.v) (dot r.v r.v) a b := by
    rw [hab]; exact dot_combo _ _ _ _
  have h4 : 4 * (dot p p) * r.Q ≤ 4 * r.capNum := by nlinarith [hcap, hQ]
  have hcapN : 4 * r.capNum = 36000000000000 * dot r.n r.n * dot r.n r.n := by
    simp only [CRow.capNum]; ring
  have hAQ : 0 < 3 * dot r.u r.u * r.Q := by positivity
  have hCQ : 0 < 3 * dot r.v r.v * r.Q := by positivity
  have ha : -r.amax ≤ a ∧ a ≤ r.amax := by
    have h1 := three_A_sq_le (dot r.u r.u) (dot r.u r.v) (dot r.v r.v) a b hB1 hB2 hAC
    rw [← hpp] at h1
    have h2 : 3 * (dot r.u r.u * a * a) * r.Q ≤ 4 * dot p p * r.Q := by nlinarith [h1, hQ]
    have h3 : 3 * (dot r.u r.u * a * a) * r.Q
        < 3 * dot r.u r.u * (r.amax + 1) * (r.amax + 1) * r.Q := by
      rw [hcapN] at h4; nlinarith [h2, h4, hra]
    have hsq : a * a < (r.amax + 1) * (r.amax + 1) := by
      by_contra hcon
      push_neg at hcon
      nlinarith [h3, hAQ, hcon]
    constructor
    · by_contra hcon
      push_neg at hcon
      nlinarith [hsq, hamax, hcon]
    · by_contra hcon
      push_neg at hcon
      nlinarith [hsq, hamax, hcon]
  have hb : -r.bmax ≤ b ∧ b ≤ r.bmax := by
    have h1 := three_C_sq_le (dot r.u r.u) (dot r.u r.v) (dot r.v r.v) a b hB1 hB2 hAC
    rw [← hpp] at h1
    have h2 : 3 * (dot r.v r.v * b * b) * r.Q ≤ 4 * dot p p * r.Q := by nlinarith [h1, hQ]
    have h3 : 3 * (dot r.v r.v * b * b) * r.Q
        < 3 * dot r.v r.v * (r.bmax + 1) * (r.bmax + 1) * r.Q := by
      rw [hcapN] at h4; nlinarith [h2, h4, hrb]
    have hsq : b * b < (r.bmax + 1) * (r.bmax + 1) := by
      by_contra hcon
      push_neg at hcon
      nlinarith [h3, hCQ, hcon]
    constructor
    · by_contra hcon
      push_neg at hcon
      nlinarith [hsq, hbmax, hcon]
    · by_contra hcon
      push_neg at hcon
      nlinarith [hsq, hbmax, hcon]
  -- the cell was checked
  have hcell : ∀ a' b' : Int, -r.amax ≤ a' → a' ≤ r.amax → -r.bmax ≤ b' → b' ≤ r.bmax →
      cellOk r a' b' = true := by
    intro a' b' h1 h2 h3 h4'
    have := List.all_eq_true.1 hbox a' (mem_irange h1 h2)
    exact List.all_eq_true.1 this b' (mem_irange h3 h4')
  -- and it produced `p`, up to sign
  rcases canon_or_neg hp0 with hc | hc
  · have h := hcell a b ha.1 ha.2 hb.1 hb.2
    simp only [cellOk, ← hab] at h
    rw [if_neg (by simpa using hp0), if_neg (by simp [hcap]), if_neg (by simp [hc]),
      if_neg (by simp [(by simpa [isPrim] using hpprim : isPrim p = true)])] at h
    obtain ⟨d, hd, hdp⟩ := mem_dirsFull_of_lookup h
    exact ⟨d, hd, Or.inl hdp⟩
  · have h := hcell (-a) (-b) (by omega) (by omega) (by omega) (by omega)
    have hnp : combo r.u r.v (-a) (-b) = V3.neg p := by rw [combo_neg, ← hab]
    have hpn0 : V3.neg p ≠ ⟨0, 0, 0⟩ := by
      intro hh; apply hp0
      obtain ⟨x, y, z⟩ := p
      simp only [V3.neg, V3.mk.injEq] at hh ⊢
      omega
    have hprimn : isPrim (V3.neg p) = true := by
      simp only [isPrim, V3.neg, beq_iff_eq]
      simp only [Int.gcd, Int.natAbs_neg]
      simpa [isPrim, Int.gcd] using hpprim
    simp only [cellOk, hnp] at h
    rw [if_neg (by simpa using hpn0), if_neg (by simp [dot_neg_self, hcap]),
      if_neg (by simp [hc]), if_neg (by simp [hprimn])] at h
    obtain ⟨d, hd, hdp⟩ := mem_dirsFull_of_lookup h
    exact ⟨d, hd, Or.inr hdp⟩

end Horizon
