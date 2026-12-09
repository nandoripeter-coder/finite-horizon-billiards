/-
  The rational branch outside the index set, part 3 (general lattice): the finite data that discharge it.

  For each short primitive normal `m` (canonical sign) a row carries
    * a `G`-reduced basis `(u, v)` of `ℤ³ ∩ m^⊥` (`u × v = ±m`) and the coefficient box `amax, bmax`;
    * an `α`-density row on a grid of `Q` residues: entry `K` names a ball and `k` with
      `|K D − Q (c·m) − Q D k| ≤ emax`, so every height is within `α = (D + 2 emax)/(2 Q D)` of a centre.
  Lemma 4.2's budget `α² det/(sG madj) + madj/(4 sG pp) < r²` is `pp · Qcap > capNum` (`budget_of_out_cap`);
  every primitive `p ⊥ m` with `pp · Qcap ≤ capNum` is in the certified list (`listed_of_in_capT`).
-/
import Horizon.LemmaGG
import Horizon.SpanPlane
import Horizon.Reduced
import Horizon.CoverAll

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace

variable {G : Sym3} {sG : Int}

theorem mem_irangeT {m a : Int} (h1 : -m ≤ a) (h2 : a ≤ m) : a ∈ irange m := by
  have hlt : (a + m).toNat < (2 * m + 1).toNat := by omega
  have heq : ((a + m).toNat : Int) - m = a := by omega
  exact List.mem_map.2 ⟨(a + m).toNat, List.mem_range.2 hlt, heq⟩

theorem combo_negT (u v : V3) (a b : Int) :
    combo u v (-a) (-b) = V3.neg (combo u v a b) := by
  simp only [combo, V3.neg, V3.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

structure TRow where
  m : V3
  u : V3
  v : V3
  emax : Int
  amax : Int
  bmax : Int
  entries : List (Nat × Int)

/-- Constants of one table: lattice `(G, sG)`, denominator `D`, grid `Q`, radius `rn/rd`. -/
structure TConst where
  G : Sym3
  sG : Int
  D : Int
  Q : Int
  rn : Int
  rd : Int

def TConst.aN (c : TConst) (r : TRow) : Int := c.D + 2 * r.emax
def TConst.aD (c : TConst) : Int := 2 * c.Q * c.D
def TConst.Qcap (c : TConst) (r : TRow) : Int :=
  4 * c.rn * c.rn * c.sG * madj c.G r.m * (c.aD * c.aD) - 4 * (c.aN r * c.aN r) * detGi c.G * (c.rd * c.rd)
def TConst.capNum (c : TConst) (r : TRow) : Int :=
  madj c.G r.m * madj c.G r.m * (c.aD * c.aD) * (c.rd * c.rd)

def TConst.basisOk (c : TConst) (r : TRow) : Bool :=
  (dot r.u r.m == 0) && (dot r.v r.m == 0)
  && ((crossI r.u r.v == r.m) || (crossI r.u r.v == ⟨-r.m.x, -r.m.y, -r.m.z⟩))
  && decide (2 * dotG c.G r.u r.v ≤ dotG c.G r.u r.u) && decide (-(dotG c.G r.u r.u) ≤ 2 * dotG c.G r.u r.v)
  && decide (dotG c.G r.u r.u ≤ dotG c.G r.v r.v)

def TConst.rangeOk (c : TConst) (r : TRow) (A m : Int) : Bool :=
  decide (4 * c.capNum r < 3 * A * (m + 1) * (m + 1) * c.Qcap r)

def TConst.cellOk (c : TConst) (dirsP : List V3) (r : TRow) (a b : Int) : Bool :=
  let p := combo r.u r.v a b
  if p == ⟨0, 0, 0⟩ then true
  else if !decide (dotG c.G p p * c.Qcap r ≤ c.capNum r) then true
  else if !canonV p then true
  else if !isPrim p then true
  else dirsP.any (fun d => d == p)

def TConst.entryOk (c : TConst) (balls : List Ball) (r : TRow) (K : Int) (ik : Nat × Int) : Bool :=
  match balls[ik.1]? with
  | none => false
  | some b => decide (|K * c.D - c.Q * dot b.c r.m - c.Q * c.D * ik.2| ≤ r.emax)

def TConst.rowAux (c : TConst) (balls : List Ball) (r : TRow) : Int → List (Nat × Int) → Bool
  | _, [] => true
  | K, ik :: rest => c.entryOk balls r K ik && c.rowAux balls r (K + 1) rest

def TConst.rowFor (c : TConst) (balls : List Ball) (dirsP : List V3) (r : TRow) : Bool :=
  c.basisOk r && decide (0 ≤ r.emax) && decide (0 < c.Qcap r) && decide (0 ≤ r.amax) && decide (0 ≤ r.bmax)
  && c.rangeOk r (dotG c.G r.u r.u) r.amax && c.rangeOk r (dotG c.G r.v r.v) r.bmax
  && (irange r.amax).all (fun a => (irange r.bmax).all (fun b => c.cellOk dirsP r a b))
  && decide (r.entries.length = c.Q.toNat) && c.rowAux balls r 0 r.entries

lemma TConst.rowAux_get (c : TConst) (balls : List Ball) (r : TRow) :
    ∀ (es : List (Nat × Int)) (K₀ : Int), c.rowAux balls r K₀ es = true →
      ∀ j : Nat, (h : j < es.length) → c.entryOk balls r (K₀ + j) es[j] = true := by
  intro es
  induction es with
  | nil => intro K₀ _ j h; simp at h
  | cons ik rest ih =>
      intro K₀ hok j hj
      simp only [TConst.rowAux, Bool.and_eq_true] at hok
      cases j with
      | zero => simpa using hok.1
      | succ j =>
          have := ih (K₀ + 1) hok.2 j (by simpa using hj)
          simpa [add_assoc, add_comm 1 (j : Int)] using this

/-- **α-density from a row.** -/
lemma TConst.cover_alpha (c : TConst) (L : LatBasis c.G c.sG) (hsG : 0 < c.sG) (hdet : 0 < detGi c.G)
    (hD : 0 < c.D) (hQ : 0 < c.Q) {balls : List Ball} {dirsP : List V3} {r : TRow}
    (hrow : c.rowFor balls dirsP r = true)
    (hprim : (Int.gcd (Int.gcd r.m.x r.m.y : ℤ) r.m.z : ℤ) = 1) (s : ℝ) :
    ∃ bl ∈ balls, ∃ N₀ : V3, |s - ⟪L.dualN r.m, L.ofE ((c.D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫|
      ≤ ((c.aN r : Int) : ℝ) / (c.aD : Int) := by
  have hdB := L.dete_ne_zero hsG hdet.ne'
  simp only [TConst.rowFor, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hlen⟩, haux⟩ := hrow
  have hQ0 : (0 : ℝ) < c.Q := by exact_mod_cast hQ
  have hD0 : (0 : ℝ) < c.D := by exact_mod_cast hD
  set K' : Int := round (s * c.Q) with hK'
  set K0 : Int := K' % c.Q with hK0
  set q : Int := K' / c.Q with hq
  have hK0nn : 0 ≤ K0 := Int.emod_nonneg _ hQ.ne'
  have hK0lt : K0 < c.Q := Int.emod_lt_of_pos _ hQ
  have hdecomp : K' = c.Q * q + K0 := by have := Int.emod_add_mul_ediv K' c.Q; rw [hK0, hq]; linarith
  have hj : K0.toNat < r.entries.length := by rw [hlen]; omega
  have hent := c.rowAux_get balls r r.entries 0 haux K0.toNat hj
  rw [show (0 : Int) + (K0.toNat : Int) = K0 by omega] at hent
  set ik := r.entries[K0.toNat] with hik
  unfold TConst.entryOk at hent
  rcases hb : balls[ik.1]? with _ | b
  · rw [hb] at hent; simp at hent
  · rw [hb] at hent
    simp only [decide_eq_true_eq] at hent
    have hbmem : b ∈ balls := List.mem_of_getElem? hb
    set e : Int := K0 * c.D - c.Q * dot b.c r.m - c.Q * c.D * ik.2 with he
    obtain ⟨N₀, hN₀⟩ := exists_dot_eq r.m hprim (ik.2 + q)
    refine ⟨b, hbmem, N₀, ?_⟩
    rw [L.inner_dualN_centre hdB, hN₀]
    have hround : |s - (K' : ℝ) / c.Q| ≤ 1 / (2 * c.Q) := by
      have h := abs_sub_round (s * c.Q)
      rw [show s - (K' : ℝ) / c.Q = (s * c.Q - (K' : ℝ)) / c.Q by field_simp, abs_div, abs_of_pos hQ0,
        div_le_div_iff₀ hQ0 (by positivity)]
      nlinarith [h]
    have hsplit : s - (((dot b.c r.m : Int) : ℝ) / c.D + ((ik.2 + q : Int) : ℝ))
        = (s - (K' : ℝ) / c.Q) + (e : ℝ) / (c.Q * c.D) := by
      rw [he, hdecomp]; push_cast; field_simp; ring
    rw [hsplit]
    have heR : |(e : ℝ)| ≤ (r.emax : ℝ) := by exact_mod_cast hent
    have habs : |(e : ℝ) / (c.Q * c.D)| = |(e : ℝ)| / (c.Q * c.D) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < c.Q * c.D)]
    calc |s - (K' : ℝ) / c.Q + (e : ℝ) / (c.Q * c.D)| ≤ |s - (K' : ℝ) / c.Q| + |(e : ℝ) / (c.Q * c.D)| :=
          abs_add_le _ _
      _ ≤ 1 / (2 * c.Q) + (r.emax : ℝ) / (c.Q * c.D) := by
          rw [habs]; gcongr
      _ = ((c.aN r : Int) : ℝ) / (c.aD : Int) := by
          simp only [TConst.aN, TConst.aD]; push_cast; field_simp; try ring

set_option maxHeartbeats 2000000 in
/-- **Nothing inside a cap is missing.** -/
theorem TConst.listed_of_in_capT (c : TConst) {balls : List Ball} {dirsP : List V3} {r : TRow}
    (hrow : c.rowFor balls dirsP r = true)
    (hmprim : (Int.gcd (Int.gcd r.m.x r.m.y : ℤ) r.m.z : ℤ) = 1)
    {p : V3} (hp0 : p ≠ ⟨0, 0, 0⟩) (hpprim : (Int.gcd (Int.gcd p.x p.y : ℤ) p.z : ℤ) = 1)
    (hperp : dot p r.m = 0) (hcap : dotG c.G p p * c.Qcap r ≤ c.capNum r)
    (hpos : ∀ x : V3, x ≠ ⟨0, 0, 0⟩ → 0 < dotG c.G x x) :
    p ∈ dirsP ∨ V3.neg p ∈ dirsP := by
  simp only [TConst.rowFor, TConst.basisOk, TConst.rangeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hcross⟩, hB1⟩, hB2⟩, hAC⟩, -⟩, hQ⟩, hamax⟩, hbmax⟩, hra⟩, hrb⟩, hbox⟩, -⟩, -⟩ := hrow
  have hm0 : r.m ≠ ⟨0, 0, 0⟩ := ne_zero_of_prim hmprim
  have hcz : crossI r.u r.v = ⟨0, 0, 0⟩ → r.m = ⟨0, 0, 0⟩ := by
    intro h0
    rcases hcross with hc | hc
    · rw [← hc, h0]
    · have e : (⟨0, 0, 0⟩ : V3) = ⟨-r.m.x, -r.m.y, -r.m.z⟩ := by rw [← h0, hc]
      have e1 : (0 : Int) = -r.m.x := congrArg V3.x e
      have e2 : (0 : Int) = -r.m.y := congrArg V3.y e
      have e3 : (0 : Int) = -r.m.z := congrArg V3.z e
      have hx : r.m.x = 0 := by omega
      have hy : r.m.y = 0 := by omega
      have hz : r.m.z = 0 := by omega
      have heta : r.m = ⟨r.m.x, r.m.y, r.m.z⟩ := rfl
      rw [heta, hx, hy, hz]
  have hu0 : r.u ≠ ⟨0, 0, 0⟩ := fun h => hm0 (hcz (by rw [h]; simp [crossI]))
  have hv0 : r.v ≠ ⟨0, 0, 0⟩ := fun h => hm0 (hcz (by rw [h]; simp [crossI]))
  have hA : 0 < dotG c.G r.u r.u := hpos _ hu0
  have hC : 0 < dotG c.G r.v r.v := hpos _ hv0
  obtain ⟨a, b, hab⟩ := exists_combo hmprim hu hv hperp hcross
  have hpp : dotG c.G p p = qform2 (dotG c.G r.u r.u) (dotG c.G r.u r.v) (dotG c.G r.v r.v) a b := by
    rw [hab]; simp only [combo, dotG, qform2]; ring
  have h4 : 4 * (dotG c.G p p) * c.Qcap r ≤ 4 * c.capNum r := by nlinarith [hcap, hQ]
  have hAQ : 0 < 3 * dotG c.G r.u r.u * c.Qcap r := by positivity
  have hCQ : 0 < 3 * dotG c.G r.v r.v * c.Qcap r := by positivity
  have ha : -r.amax ≤ a ∧ a ≤ r.amax := by
    have h1 := three_A_sq_le _ _ _ a b hB1 hB2 hAC
    rw [← hpp] at h1
    have h2 : 3 * (dotG c.G r.u r.u * a * a) * c.Qcap r ≤ 4 * dotG c.G p p * c.Qcap r := by nlinarith [h1, hQ]
    have h3 : 3 * (dotG c.G r.u r.u * a * a) * c.Qcap r
        < 3 * dotG c.G r.u r.u * (r.amax + 1) * (r.amax + 1) * c.Qcap r := by nlinarith [h2, h4, hra]
    have hsq : a * a < (r.amax + 1) * (r.amax + 1) := by
      by_contra hcon; push Not at hcon; nlinarith [h3, hAQ, hcon]
    have habs := abs_lt_of_sq_lt_sq (by nlinarith [hsq] : a ^ 2 < (r.amax + 1) ^ 2) (by omega)
    have := abs_lt.mp habs
    omega
  have hb : -r.bmax ≤ b ∧ b ≤ r.bmax := by
    have h1 := three_C_sq_le _ _ _ a b hB1 hB2 hAC
    rw [← hpp] at h1
    have h2 : 3 * (dotG c.G r.v r.v * b * b) * c.Qcap r ≤ 4 * dotG c.G p p * c.Qcap r := by nlinarith [h1, hQ]
    have h3 : 3 * (dotG c.G r.v r.v * b * b) * c.Qcap r
        < 3 * dotG c.G r.v r.v * (r.bmax + 1) * (r.bmax + 1) * c.Qcap r := by nlinarith [h2, h4, hrb]
    have hsq : b * b < (r.bmax + 1) * (r.bmax + 1) := by
      by_contra hcon; push Not at hcon; nlinarith [h3, hCQ, hcon]
    have habs := abs_lt_of_sq_lt_sq (by nlinarith [hsq] : b ^ 2 < (r.bmax + 1) ^ 2) (by omega)
    have := abs_lt.mp habs
    omega
  have hcell : ∀ a' b' : Int, -r.amax ≤ a' → a' ≤ r.amax → -r.bmax ≤ b' → b' ≤ r.bmax →
      c.cellOk dirsP r a' b' = true := by
    intro a' b' h1 h2 h3 h4'
    have := List.all_eq_true.1 hbox a' (mem_irangeT h1 h2)
    exact List.all_eq_true.1 this b' (mem_irangeT h3 h4')
  have hdotneg : dotG c.G (V3.neg p) (V3.neg p) = dotG c.G p p := by simp only [V3.neg, dotG]; ring
  rcases canon_or_neg hp0 with hcn | hcn
  · have h := hcell a b ha.1 ha.2 hb.1 hb.2
    simp only [TConst.cellOk, ← hab] at h
    rw [if_neg (by simpa using hp0), if_neg (by simp [hcap]), if_neg (by simp [hcn]),
      if_neg (by simp [(by simpa [isPrim] using hpprim : isPrim p = true)])] at h
    obtain ⟨d, hd, hdp⟩ := List.any_eq_true.1 h
    left; rw [← (beq_iff_eq.1 hdp)]; exact hd
  · have h := hcell (-a) (-b) (by omega) (by omega) (by omega) (by omega)
    have hnp : combo r.u r.v (-a) (-b) = V3.neg p := by rw [combo_negT, ← hab]
    have hpn0 : V3.neg p ≠ ⟨0, 0, 0⟩ := by
      intro hh; apply hp0
      obtain ⟨x, y, z⟩ := p
      simp only [V3.neg, V3.mk.injEq] at hh ⊢
      omega
    have hprimn : isPrim (V3.neg p) = true := by
      simp only [isPrim, V3.neg, beq_iff_eq]
      simp only [Int.gcd, Int.natAbs_neg]
      simpa [isPrim, Int.gcd] using hpprim
    simp only [TConst.cellOk, hnp] at h
    rw [if_neg (by simpa using hpn0), if_neg (by simp [hdotneg, hcap]), if_neg (by simp [hcn]),
      if_neg (by simp [hprimn])] at h
    obtain ⟨d, hd, hdp⟩ := List.any_eq_true.1 h
    right; rw [← (beq_iff_eq.1 hdp)]; exact hd

/-- **Outside the cap, the Lemma-G budget holds.** -/
lemma TConst.budget_of_out_cap (c : TConst) (r : TRow) (hsG : 0 < c.sG) (hdet : 0 < detGi c.G)
    (hrd : 0 < c.rd) (hmadj : 0 < madj c.G r.m) {p : V3} (hpp : 0 < dotG c.G p p)
    (hD : 0 < c.D) (hQ : 0 < c.Q) (hout : c.capNum r < dotG c.G p p * c.Qcap r) :
    (((c.aN r : Int) : ℝ) / (c.aD : Int)) ^ 2 * (detGi c.G : ℝ) / ((c.sG : ℝ) * madj c.G r.m)
      + (madj c.G r.m : ℝ) / (4 * ((c.sG : ℝ) * dotG c.G p p)) < ((c.rn : ℝ) / c.rd) ^ 2 := by
  have hs0 : (0 : ℝ) < c.sG := by exact_mod_cast hsG
  have hM : (0 : ℝ) < madj c.G r.m := by exact_mod_cast hmadj
  have hP : (0 : ℝ) < dotG c.G p p := by exact_mod_cast hpp
  have hrdR : (0 : ℝ) < c.rd := by exact_mod_cast hrd
  have haD : (0 : ℝ) < (c.aD : Int) := by simp only [TConst.aD]; push_cast; positivity
  have houtR : ((c.capNum r : Int) : ℝ) < ((dotG c.G p p : Int) : ℝ) * ((c.Qcap r : Int) : ℝ) := by
    exact_mod_cast hout
  simp only [TConst.capNum, TConst.Qcap] at houtR
  push_cast at houtR ⊢
  rw [div_pow, div_pow]
  rw [show (((c.aN r : ℝ)) ^ 2 / ((c.aD : ℝ)) ^ 2 * (detGi c.G : ℝ) / ((c.sG : ℝ) * madj c.G r.m)
        + (madj c.G r.m : ℝ) / (4 * ((c.sG : ℝ) * dotG c.G p p)))
      = (4 * (c.aN r : ℝ) ^ 2 * (detGi c.G : ℝ) * dotG c.G p p + (madj c.G r.m : ℝ) ^ 2 * (c.aD : ℝ) ^ 2)
        / (4 * (c.aD : ℝ) ^ 2 * ((c.sG : ℝ) * madj c.G r.m) * dotG c.G p p) by
      field_simp; try ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [houtR, hrdR, hs0, hM, hP, haD]

end
end Horizon
