/-
  The planar covering for a general lattice: heights along DUAL normals.  For an integer functional `m`
  (a dual-lattice vector `n = dualN m`), the centres `Ψ (D⁻¹ c + N)` sit at heights
  `⟪n, ·⟫ = c·m / D + N·m`, and the planar branch needs every real `s` within `r ‖n‖` of one of them.

  * `norm_dualN_sq`: `‖dualN m‖² = sG · mᵀ adj(Gi) m / det Gi` (Lagrange identity + `det B² = det Gram`).
  * `cover_large`: if `4 r² ‖n‖² > 1` one ball suffices (its heights are spaced 1 apart, `m` primitive).
-/
import Horizon.LatTrich

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

/-- `mᵀ adj(Gi) m` (adjugate of the symmetric `Gi`). -/
def madj (G : Sym3) (m : V3) : Int :=
  (G.a22 * G.a33 - G.a23 * G.a23) * m.x * m.x + (G.a11 * G.a33 - G.a13 * G.a13) * m.y * m.y
  + (G.a11 * G.a22 - G.a12 * G.a12) * m.z * m.z
  + 2 * (G.a13 * G.a23 - G.a12 * G.a33) * m.x * m.y
  + 2 * (G.a12 * G.a23 - G.a13 * G.a22) * m.x * m.z
  + 2 * (G.a12 * G.a13 - G.a11 * G.a23) * m.y * m.z

/-- The heights of a centre along `dualN m`. -/
lemma LatBasis.inner_dualN_centre (hdB : dete L.b1 L.b2 L.b3 ≠ 0) (D : Int) (c N m : V3) :
    ⟪L.dualN m, L.ofE ((D : ℝ)⁻¹ • c.toE) + L.e N⟫ = ((dot c m : Int) : ℝ) / D + ((dot N m : Int) : ℝ) := by
  rw [← L.ofE_toE N, ← L.ofE_add, L.inner_dualN hdB]
  simp only [V3.toE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dot]
  simp
  push_cast
  ring

/-- Lagrange: `‖Σ mᵢ (bⱼ × bₖ)‖²` in terms of the Gram entries. -/
lemma LatBasis.norm_cross_comb_sq (m : V3) :
    ‖(m.x : ℝ) • crossE L.b2 L.b3 + (m.y : ℝ) • crossE L.b3 L.b1 + (m.z : ℝ) • crossE L.b1 L.b2‖ ^ 2
    = (⟪L.b2, L.b2⟫ * ⟪L.b3, L.b3⟫ - ⟪L.b2, L.b3⟫ * ⟪L.b2, L.b3⟫) * m.x * m.x
      + (⟪L.b1, L.b1⟫ * ⟪L.b3, L.b3⟫ - ⟪L.b1, L.b3⟫ * ⟪L.b1, L.b3⟫) * m.y * m.y
      + (⟪L.b1, L.b1⟫ * ⟪L.b2, L.b2⟫ - ⟪L.b1, L.b2⟫ * ⟪L.b1, L.b2⟫) * m.z * m.z
      + 2 * (⟪L.b1, L.b3⟫ * ⟪L.b2, L.b3⟫ - ⟪L.b1, L.b2⟫ * ⟪L.b3, L.b3⟫) * m.x * m.y
      + 2 * (⟪L.b1, L.b2⟫ * ⟪L.b2, L.b3⟫ - ⟪L.b1, L.b3⟫ * ⟪L.b2, L.b2⟫) * m.x * m.z
      + 2 * (⟪L.b1, L.b2⟫ * ⟪L.b1, L.b3⟫ - ⟪L.b1, L.b1⟫ * ⟪L.b2, L.b3⟫) * m.y * m.z := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [crossE, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

/-- `‖dualN m‖² = sG · madj m / det Gi`. -/
lemma LatBasis.norm_dualN_sq (hsG : 0 < sG) (hdet : detGi G ≠ 0) (m : V3) :
    ‖L.dualN m‖ ^ 2 = (sG : ℝ) * (madj G m : ℝ) / (detGi G : ℝ) := by
  have hdB := L.dete_ne_zero hsG hdet
  have hs0 : (sG : ℝ) ≠ 0 := by exact_mod_cast hsG.ne'
  have hd0 : ((detGi G : Int) : ℝ) ≠ 0 := by exact_mod_cast hdet
  have hsq := L.dete_sq
  rw [L.h11, L.h12, L.h13, L.h22, L.h23, L.h33] at hsq
  have hcomb := L.norm_cross_comb_sq m
  rw [L.h11, L.h12, L.h13, L.h22, L.h23, L.h33] at hcomb
  rw [LatBasis.dualN, norm_smul, mul_pow, hcomb, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, hsq]
  simp only [madj, detGi]
  push_cast
  field_simp
  try ring

/-- **Large dual normals.**  If `4 rn² sG madj > rd² det Gi` (det Gi > 0), one ball's heights already cover:
for primitive `m` they are `c·m/D + ℤ`. -/
lemma LatBasis.cover_large (hsG : 0 < sG) (hdet : 0 < detGi G) {D : Int} (hD : 0 < D) (bl : Ball)
    (hrn : 0 < bl.rn) (hrd : 0 < bl.rd) {m : V3}
    (hprim : (Int.gcd (Int.gcd m.x m.y : ℤ) m.z : ℤ) = 1)
    (hbig : bl.rd * bl.rd * detGi G < 4 * bl.rn * bl.rn * sG * madj G m) (s : ℝ) :
    ∃ N₀ : V3, |s - ⟪L.dualN m, L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫|
      < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖ := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  set h : ℝ := ((dot bl.c m : Int) : ℝ) / D with hh
  obtain ⟨N₀, hN₀⟩ := exists_dot_eq m hprim (round (s - h))
  refine ⟨N₀, ?_⟩
  rw [L.inner_dualN_centre hdB, ← hh, hN₀]
  have h1 : |s - (h + ((round (s - h) : Int) : ℝ))| ≤ 1 / 2 := by
    have := abs_sub_round (s - h)
    rw [show s - (h + ((round (s - h) : Int) : ℝ)) = (s - h) - ((round (s - h) : Int) : ℝ) by ring]
    exact this
  have hn2 := L.norm_dualN_sq hsG hdet.ne' m
  have hrd0 : (0 : ℝ) < bl.rd := by exact_mod_cast hrd
  have hrn0 : (0 : ℝ) < bl.rn := by exact_mod_cast hrn
  have hdet0 : (0 : ℝ) < detGi G := by exact_mod_cast hdet
  have hbigR : (bl.rd : ℝ) * bl.rd * detGi G < 4 * bl.rn * bl.rn * sG * (madj G m : ℝ) := by exact_mod_cast hbig
  -- (r ‖n‖)² > 1/4
  have hq : (1 : ℝ) / 2 < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖ := by
    have hpos : 0 ≤ ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖ := by positivity
    have hsq : ((1 : ℝ) / 2) ^ 2 < (((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖) ^ 2 := by
      rw [mul_pow, hn2, div_pow, div_pow, div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hbigR]
    exact lt_of_pow_lt_pow_left₀ 2 hpos hsq
  linarith

/-! ### Small dual normals: a grid of `Q` residues per row -/

/-- One row: for the functional `m`, entry `K` (`K = 0 … Q−1`) names a ball and an integer `k` such that the
height `c·m/D + k` is within the certified distance of `K/Q`. -/
structure RowG where
  m : V3
  entries : List (Nat × Int)

/-- The entry test, cleared of denominators: with `e = K D − Q (c·m) − Q D k`,
`(D + 2|e|)² rd² det < 4 Q² D² rn² sG madj`  ⇔  `1/(2Q) + |e|/(QD) < r ‖dualN m‖`. -/
def entryOk (G : Sym3) (sG D Q : Int) (balls : List Ball) (m : V3) (K : Int) (ik : Nat × Int) : Bool :=
  match balls[ik.1]? with
  | none => false
  | some b =>
      let e := K * D - Q * dot b.c m - Q * D * ik.2
      decide (0 < b.rn ∧ 0 < b.rd ∧
        (D + 2 * |e|) * (D + 2 * |e|) * (b.rd * b.rd) * detGi G
          < 4 * (Q * Q) * (D * D) * (b.rn * b.rn) * sG * madj G m)

def rowOkAux (G : Sym3) (sG D Q : Int) (balls : List Ball) (m : V3) : Int → List (Nat × Int) → Bool
  | _, [] => true
  | K, ik :: rest => entryOk G sG D Q balls m K ik && rowOkAux G sG D Q balls m (K + 1) rest

def rowOk (G : Sym3) (sG D Q : Int) (balls : List Ball) (row : RowG) : Bool :=
  decide (row.entries.length = Q.toNat) && rowOkAux G sG D Q balls row.m 0 row.entries

lemma rowOkAux_get (G : Sym3) (sG D Q : Int) (balls : List Ball) (m : V3) :
    ∀ (es : List (Nat × Int)) (K₀ : Int), rowOkAux G sG D Q balls m K₀ es = true →
      ∀ j : Nat, (h : j < es.length) → entryOk G sG D Q balls m (K₀ + j) es[j] = true := by
  intro es
  induction es with
  | nil => intro K₀ _ j h; simp at h
  | cons ik rest ih =>
      intro K₀ hok j hj
      simp only [rowOkAux, Bool.and_eq_true] at hok
      cases j with
      | zero => simpa using hok.1
      | succ j =>
          have := ih (K₀ + 1) hok.2 j (by simpa using hj)
          simpa [add_assoc, add_comm 1 (j : Int)] using this

/-- **A checked row covers every real height** (primitive `m`). -/
lemma LatBasis.cover_row (hsG : 0 < sG) (hdet : 0 < detGi G) {D Q : Int} (hD : 0 < D) (hQ : 0 < Q)
    {balls : List Ball} {row : RowG} (hrow : rowOk G sG D Q balls row = true)
    (hprim : (Int.gcd (Int.gcd row.m.x row.m.y : ℤ) row.m.z : ℤ) = 1) (s : ℝ) :
    ∃ bl ∈ balls, ∃ N₀ : V3, |s - ⟪L.dualN row.m, L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫|
      < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN row.m‖ := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hlen, haux⟩ := hrow
  set m := row.m with hm
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set K' : Int := round (s * Q) with hK'
  set K0 : Int := K' % Q with hK0
  set q : Int := K' / Q with hq
  have hK0nn : 0 ≤ K0 := Int.emod_nonneg _ hQ.ne'
  have hK0lt : K0 < Q := Int.emod_lt_of_pos _ hQ
  have hdecomp : K' = Q * q + K0 := by have := Int.emod_add_mul_ediv K' Q; rw [hK0, hq]; linarith
  have hj : K0.toNat < row.entries.length := by rw [hlen]; omega
  have hent := rowOkAux_get G sG D Q balls m row.entries 0 haux K0.toNat hj
  rw [show (0 : Int) + (K0.toNat : Int) = K0 by omega] at hent
  set ik := row.entries[K0.toNat] with hik
  unfold entryOk at hent
  rcases hb : balls[ik.1]? with _ | b
  · rw [hb] at hent; simp at hent
  · rw [hb] at hent
    simp only [decide_eq_true_eq] at hent
    obtain ⟨hrn, hrd, hineq⟩ := hent
    have hbmem : b ∈ balls := List.mem_of_getElem? hb
    set e : Int := K0 * D - Q * dot b.c m - Q * D * ik.2 with he
    obtain ⟨N₀, hN₀⟩ := exists_dot_eq m hprim (ik.2 + q)
    refine ⟨b, hbmem, N₀, ?_⟩
    rw [L.inner_dualN_centre hdB, hN₀]
    -- |s − K'/Q| ≤ 1/(2Q)
    have hround : |s - (K' : ℝ) / Q| ≤ 1 / (2 * Q) := by
      have h := abs_sub_round (s * Q)
      rw [show s - (K' : ℝ) / Q = (s * Q - (K' : ℝ)) / Q by field_simp, abs_div, abs_of_pos hQ0,
        div_le_div_iff₀ hQ0 (by positivity)]
      nlinarith [h]
    have hsplit : s - (((dot b.c m : Int) : ℝ) / D + ((ik.2 + q : Int) : ℝ))
        = (s - (K' : ℝ) / Q) + (e : ℝ) / (Q * D) := by
      rw [he, hdecomp]; push_cast; field_simp; ring
    rw [hsplit]
    have hbound : |s - (K' : ℝ) / Q + (e : ℝ) / (Q * D)| ≤ ((D : ℝ) + 2 * |(e : ℝ)|) / (2 * Q * D) := by
      calc |s - (K' : ℝ) / Q + (e : ℝ) / (Q * D)| ≤ |s - (K' : ℝ) / Q| + |(e : ℝ) / (Q * D)| := abs_add_le _ _
        _ ≤ 1 / (2 * Q) + |(e : ℝ)| / (Q * D) := by
            have habs : |(e : ℝ) / (Q * D)| = |(e : ℝ)| / (Q * D) := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Q * D)]
            linarith [hround, habs]
        _ = ((D : ℝ) + 2 * |(e : ℝ)|) / (2 * Q * D) := by field_simp; try ring
    refine lt_of_le_of_lt hbound ?_
    have hn2 := L.norm_dualN_sq hsG hdet.ne' m
    have hrd0 : (0 : ℝ) < b.rd := by exact_mod_cast hrd
    have hdet0 : (0 : ℝ) < detGi G := by exact_mod_cast hdet
    have hineqR : ((D : ℝ) + 2 * |(e : ℝ)|) * ((D : ℝ) + 2 * |(e : ℝ)|) * ((b.rd : ℝ) * b.rd) * detGi G
        < 4 * ((Q : ℝ) * Q) * ((D : ℝ) * D) * ((b.rn : ℝ) * b.rn) * sG * madj G m := by
      have := hineq; push_cast at this ⊢; exact_mod_cast this
    have hpos : 0 ≤ ((b.rn : ℝ) / b.rd) * ‖L.dualN m‖ := by
      have : (0:ℝ) < b.rn := by exact_mod_cast hrn
      positivity
    have hlhs : 0 ≤ ((D : ℝ) + 2 * |(e : ℝ)|) / (2 * Q * D) := by positivity
    have hsq : (((D : ℝ) + 2 * |(e : ℝ)|) / (2 * Q * D)) ^ 2 < (((b.rn : ℝ) / b.rd) * ‖L.dualN m‖) ^ 2 := by
      rw [mul_pow, hn2, div_pow, div_pow, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hineqR]
    exact lt_of_pow_lt_pow_left₀ 2 hpos hsq

/-! ### All dual normals -/

lemma LatBasis.dualN_scale {m m' : V3} {g : Int} (hx : m.x = g * m'.x) (hy : m.y = g * m'.y)
    (hz : m.z = g * m'.z) : L.dualN m = (g : ℝ) • L.dualN m' := by
  simp only [LatBasis.dualN, hx, hy, hz]
  push_cast
  rw [smul_comm]
  congr 1
  simp only [mul_smul, smul_add]

def primB (m : V3) : Bool := decide ((Int.gcd (Int.gcd m.x m.y : ℤ) m.z : ℤ) = 1)

def largeB (G : Sym3) (sG : Int) (b : Ball) (m : V3) : Bool :=
  decide (b.rd * b.rd * detGi G < 4 * b.rn * b.rn * sG * madj G m)

/-- The range `[-R, R]` and the box `|mᵢ| ≤ R`, as lists. -/
def rangeList (R : Nat) : List Int := (List.range (2 * R + 1)).map (fun i : Nat => (i : Int) - (R : Int))

def boxList (R : Nat) : List V3 :=
  (rangeList R).flatMap fun a => (rangeList R).flatMap fun b => (rangeList R).map fun c => ⟨a, b, c⟩

lemma mem_rangeList {R : Nat} {a : Int} (h : |a| ≤ R) : a ∈ rangeList R := by
  rw [abs_le] at h
  have hnn : 0 ≤ a + R := by omega
  have hc := Int.toNat_of_nonneg hnn
  refine List.mem_map.2 ⟨(a + R).toNat, List.mem_range.2 ?_, ?_⟩
  · omega
  · rw [hc]; ring

lemma mem_boxList {R : Nat} {m : V3} (hx : |m.x| ≤ R) (hy : |m.y| ≤ R) (hz : |m.z| ≤ R) : m ∈ boxList R :=
  List.mem_flatMap.2 ⟨m.x, mem_rangeList hx, List.mem_flatMap.2 ⟨m.y, mem_rangeList hy,
    List.mem_map.2 ⟨m.z, mem_rangeList hz, rfl⟩⟩⟩

/-- **The planar covering for every nonzero dual normal**, from: checked rows, a box check (every primitive `m`
in `|mᵢ| ≤ R` is large or has a row), and a lower bound `madj m ≥ (mn/md)|m|²` making everything outside the
box large. -/
theorem LatBasis.covers_all (hsG : 0 < sG) (hdet : 0 < detGi G) {D Q : Int} (hD : 0 < D) (hQ : 0 < Q)
    {balls : List Ball} {b0 : Ball} (hb0 : b0 ∈ balls) (hrn0 : 0 < b0.rn) (hrd0 : 0 < b0.rd)
    {rows : List RowG} (hrows : rows.all (rowOk G sG D Q balls) = true) (R : Nat)
    (hbox : (boxList R).all (fun m => !primB m || largeB G sG b0 m || rows.any (fun row => row.m == m)) = true)
    (mn md : Int) (hmd : 0 < md)
    (hsos : ∀ m : V3, (mn : ℝ) / md * ((m.x : ℝ) ^ 2 + (m.y : ℝ) ^ 2 + (m.z : ℝ) ^ 2) ≤ (madj G m : ℝ))
    (hfar : b0.rd * b0.rd * detGi G * md < 4 * b0.rn * b0.rn * sG * mn * ((R + 1) * (R + 1)))
    (hmn : 0 ≤ mn)
    (m : V3) (hm : m ≠ ⟨0, 0, 0⟩) (s : ℝ) :
    ∃ bl ∈ balls, ∃ N₀ : V3, |s - ⟪L.dualN m, L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫|
      < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖ := by
  obtain ⟨m', g, hg, hx, hy, hz, hprim⟩ := exists_primitive m hm
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  -- the primitive case
  have prim : ∀ s' : ℝ, ∃ bl ∈ balls, ∃ N₀ : V3, |s' - ⟪L.dualN m', L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫|
      < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m'‖ := by
    intro s'
    have hlarge_or : largeB G sG b0 m' = true ∨ ∃ row ∈ rows, row.m = m' := by
      by_cases hin : |m'.x| ≤ R ∧ |m'.y| ≤ R ∧ |m'.z| ≤ R
      · have hmem := mem_boxList hin.1 hin.2.1 hin.2.2
        have := List.all_eq_true.mp hbox m' hmem
        have hp : primB m' = true := by simp [primB, hprim]
        simp only [hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
        exact this
      · left
        simp only [largeB, decide_eq_true_eq]
        have hsq : ((R : ℝ) + 1) ^ 2 ≤ (m'.x : ℝ) ^ 2 + (m'.y : ℝ) ^ 2 + (m'.z : ℝ) ^ 2 := by
          have h3 : ¬ (|m'.x| ≤ R) ∨ ¬ (|m'.y| ≤ R) ∨ ¬ (|m'.z| ≤ R) := by tauto
          have key : ∀ a : Int, ¬ (|a| ≤ R) → ((R : ℝ) + 1) ^ 2 ≤ (a : ℝ) ^ 2 := by
            intro a ha
            have : (R : Int) + 1 ≤ |a| := by omega
            have : ((R : ℝ) + 1) ≤ |(a : ℝ)| := by exact_mod_cast this
            nlinarith [abs_nonneg (a : ℝ), sq_abs (a : ℝ)]
          rcases h3 with h | h | h
          · nlinarith [key _ h, sq_nonneg (m'.y : ℝ), sq_nonneg (m'.z : ℝ)]
          · nlinarith [key _ h, sq_nonneg (m'.x : ℝ), sq_nonneg (m'.z : ℝ)]
          · nlinarith [key _ h, sq_nonneg (m'.x : ℝ), sq_nonneg (m'.y : ℝ)]
        have hmdR : (0 : ℝ) < md := by exact_mod_cast hmd
        have hmnR : (0 : ℝ) ≤ mn := by exact_mod_cast hmn
        have hlow : (mn : ℝ) / md * ((R : ℝ) + 1) ^ 2 ≤ (madj G m' : ℝ) :=
          le_trans (by gcongr) (hsos m')
        have hfarR : (b0.rd : ℝ) * b0.rd * detGi G * md < 4 * b0.rn * b0.rn * sG * mn * (((R : ℝ) + 1) * ((R : ℝ) + 1)) := by
          exact_mod_cast hfar
        have hsG0 : (0 : ℝ) < sG := by exact_mod_cast hsG
        have hrn0R : (0 : ℝ) < b0.rn := by exact_mod_cast hrn0
        have : (b0.rd : ℝ) * b0.rd * detGi G < 4 * b0.rn * b0.rn * sG * (madj G m' : ℝ) := by
          have h1 : (mn : ℝ) * ((R : ℝ) + 1) ^ 2 ≤ md * (madj G m' : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hmdR] at hlow; linarith
          have h2 : 0 < 4 * (b0.rn : ℝ) * b0.rn * sG := by positivity
          nlinarith [h1, h2, hfarR, hmdR]
        exact_mod_cast this
    rcases hlarge_or with hl | ⟨row, hrow, hrm⟩
    · simp only [largeB, decide_eq_true_eq] at hl
      obtain ⟨N₀, hN₀⟩ := L.cover_large hsG hdet hD b0 hrn0 hrd0 hprim hl s'
      exact ⟨b0, hb0, N₀, hN₀⟩
    · have hok := List.all_eq_true.mp hrows row hrow
      subst hrm
      exact L.cover_row hsG hdet hD hQ hok hprim s'
  -- scale back
  obtain ⟨bl, hbl, N₀, hN⟩ := prim (s / g)
  refine ⟨bl, hbl, N₀, ?_⟩
  rw [L.dualN_scale hx hy hz, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hg0]
  have : s - (g : ℝ) * ⟪L.dualN m', L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫
      = (g : ℝ) * (s / g - ⟪L.dualN m', L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫) := by
    field_simp
  rw [this, abs_mul, abs_of_pos hg0]
  have := mul_lt_mul_of_pos_left hN hg0
  linarith

end
end Horizon
