/-
  Layer 6 for a general lattice: disjointness of the balls `‖·‖_G < r` around `D⁻¹ c + ℤ³`, where
  `‖w‖_G² = Q w = wᵀ (Gi / sG) w` (lattice coordinates).  Same two-case structure as `Disjoint.lean`:

  * near translates `n ∈ box K`: an integer test, `dotG (sep) (sep) · (rd₁ rd₂)² > (rn₁ rd₂ + rn₂ rd₁)² · D² · sG`;
  * far translates: some coordinate of `n` has `|n_k| ≥ K + 1`, so the corresponding coordinate of
    `w = D⁻¹ c₁ − D⁻¹ c₂ − n` has `|w_k| > K` (centres in `[0,1)`), and a lower bound `μ ‖w‖² ≤ Q w`
    (a HYPOTHESIS here, supplied per table by a sum-of-squares identity) gives `Q w > μ K²`;
    the integer test `μ K² ≥ (r₁ + r₂)²` closes it.
-/
import Horizon.Disjoint
import Horizon.CheckG

namespace Horizon

noncomputable section

/-- `Q w = wᵀ Gi w / sG` for a real 3-vector given by coordinates. -/
def qG (G : Sym3) (sG : Int) (w : E) : ℝ :=
  ((G.a11 : ℝ) * w 0 * w 0 + 2 * G.a12 * w 0 * w 1 + 2 * G.a13 * w 0 * w 2
    + G.a22 * w 1 * w 1 + 2 * G.a23 * w 1 * w 2 + G.a33 * w 2 * w 2) / sG

lemma dotG_eq (G : Sym3) (a b : V3) : dotG G a b =
    a.x * (G.a11 * b.x + G.a12 * b.y + G.a13 * b.z)
    + a.y * (G.a12 * b.x + G.a22 * b.y + G.a23 * b.z)
    + a.z * (G.a13 * b.x + G.a23 * b.y + G.a33 * b.z) := rfl

/-- `Q (D⁻¹ s) = dotG s s / (sG D²)` for an integer vector `s`. -/
lemma qG_smul_toE (G : Sym3) (sG D : Int) (hD : 0 < D) (s : V3) :
    qG G sG ((D : ℝ)⁻¹ • s.toE) = ((dotG G s s : Int) : ℝ) / ((sG : ℝ) * D * D) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [qG, dotG_eq, V3.toE, PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- `G`-separation test with the box size `K` of neighbours. -/
def sepOkG (G : Sym3) (sG D : Int) (b1 b2 : Ball) (n : V3) : Bool :=
  let w := sep D b1 b2 n
  decide ((b1.rn * b2.rd + b2.rn * b1.rd) * (b1.rn * b2.rd + b2.rn * b1.rd) * (D * D) * sG
    < dotG G w w * ((b1.rd * b2.rd) * (b1.rd * b2.rd)))

/-- Near translates: the integer test is a strict `G`-separation. -/
lemma qG_gt_of_sepOkG {G : Sym3} {sG D : Int} (hsG : 0 < sG) (hD : 0 < D) {b1 b2 : Ball} {n : V3}
    (hn1 : 0 < b1.rn) (hd1 : 0 < b1.rd) (hn2 : 0 < b2.rn) (hd2 : 0 < b2.rd)
    (h : sepOkG G sG D b1 b2 n = true) :
    ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2
      < qG G sG ((D : ℝ)⁻¹ • (sep D b1 b2 n).toE) := by
  simp only [sepOkG, decide_eq_true_eq] at h
  rw [qG_smul_toE G sG D hD]
  have hsG0 : (0 : ℝ) < sG := by exact_mod_cast hsG
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hd1R : (0 : ℝ) < b1.rd := by exact_mod_cast hd1
  have hd2R : (0 : ℝ) < b2.rd := by exact_mod_cast hd2
  have hR : ((b1.rn : ℝ) * b2.rd + (b2.rn : ℝ) * b1.rd) * ((b1.rn : ℝ) * b2.rd + (b2.rn : ℝ) * b1.rd)
        * ((D : ℝ) * D) * sG
      < ((dotG G (sep D b1 b2 n) (sep D b1 b2 n) : Int) : ℝ)
        * (((b1.rd : ℝ) * b2.rd) * ((b1.rd : ℝ) * b2.rd)) := by
    exact_mod_cast h
  rw [div_add_div _ _ (ne_of_gt hd1R) (ne_of_gt hd2R), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hR]

/-- `μ = mn / md` bounds the radii: `(r₁ + r₂)² ≤ μ`, cleared of denominators. -/
def radOkG (mn md : Int) (b1 b2 : Ball) : Bool :=
  decide ((b1.rn * b2.rd + b2.rn * b1.rd) * (b1.rn * b2.rd + b2.rn * b1.rd) * md
    ≤ mn * ((b1.rd * b2.rd) * (b1.rd * b2.rd)))

/-- Far translates: outside the 27 neighbours some coordinate of `sep` exceeds `D` in absolute value,
so with `μ ‖w‖² ≤ Q w` (hypothesis) the `G`-distance exceeds `√μ ≥ r₁ + r₂`. -/
lemma qG_gt_of_far {G : Sym3} {sG D mn md : Int} (hD : 0 < D) (hmn : 0 < mn) (hmd : 0 < md)
    (hsos : ∀ w : E, ((mn : ℝ) / md) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) ≤ qG G sG w)
    {b1 b2 : Ball} {n : V3} (hd1 : 0 < b1.rd) (hd2 : 0 < b2.rd)
    (hc1 : inCell D b1 = true) (hc2 : inCell D b2 = true) (hnb : n ∉ nbrs)
    (hrad : radOkG mn md b1 b2 = true) :
    ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2
      < qG G sG ((D : ℝ)⁻¹ • (sep D b1 b2 n).toE) := by
  have hbig : D * D < dot (sep D b1 b2 n) (sep D b1 b2 n) := dot_sep_big hD hc1 hc2 hnb
  set s := sep D b1 b2 n with hs
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hbigR : (D : ℝ) * D < (s.x : ℝ) * s.x + (s.y : ℝ) * s.y + (s.z : ℝ) * s.z := by
    have := hbig; simp only [dot] at this; exact_mod_cast this
  have hw := hsos ((D : ℝ)⁻¹ • s.toE)
  simp only [V3.toE, PiLp.smul_apply, smul_eq_mul] at hw
  simp only [radOkG, decide_eq_true_eq] at hrad
  have hd1R : (0 : ℝ) < b1.rd := by exact_mod_cast hd1
  have hd2R : (0 : ℝ) < b2.rd := by exact_mod_cast hd2
  have hmnR : (0 : ℝ) < mn := by exact_mod_cast hmn
  have hmdR : (0 : ℝ) < md := by exact_mod_cast hmd
  have hradR : ((b1.rn : ℝ) * b2.rd + (b2.rn : ℝ) * b1.rd) * ((b1.rn : ℝ) * b2.rd + (b2.rn : ℝ) * b1.rd) * md
      ≤ mn * (((b1.rd : ℝ) * b2.rd) * ((b1.rd : ℝ) * b2.rd)) := by exact_mod_cast hrad
  -- the coordinates of D⁻¹ s, squared and summed, exceed 1
  have hsum : 1 < ((D : ℝ)⁻¹ * s.x) * ((D : ℝ)⁻¹ * s.x) + ((D : ℝ)⁻¹ * s.y) * ((D : ℝ)⁻¹ * s.y)
      + ((D : ℝ)⁻¹ * s.z) * ((D : ℝ)⁻¹ * s.z) := by
    have : ((D : ℝ)⁻¹ * s.x) * ((D : ℝ)⁻¹ * s.x) + ((D : ℝ)⁻¹ * s.y) * ((D : ℝ)⁻¹ * s.y)
        + ((D : ℝ)⁻¹ * s.z) * ((D : ℝ)⁻¹ * s.z)
        = ((s.x : ℝ) * s.x + (s.y : ℝ) * s.y + (s.z : ℝ) * s.z) / ((D : ℝ) * D) := by
      field_simp
    rw [this, lt_div_iff₀ (by positivity)]; linarith
  have hmu : ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2 ≤ (mn : ℝ) / md := by
    rw [div_add_div _ _ (ne_of_gt hd1R) (ne_of_gt hd2R), div_pow, div_le_div_iff₀ (by positivity) hmdR]
    nlinarith [hradR]
  have hpos : (0 : ℝ) < (mn : ℝ) / md := by positivity
  calc ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2 ≤ (mn : ℝ) / md := hmu
    _ < (mn : ℝ) / md * (((D : ℝ)⁻¹ * s.x) * ((D : ℝ)⁻¹ * s.x) + ((D : ℝ)⁻¹ * s.y) * ((D : ℝ)⁻¹ * s.y)
          + ((D : ℝ)⁻¹ * s.z) * ((D : ℝ)⁻¹ * s.z)) := by nlinarith [hsum, hpos]
    _ ≤ _ := hw

/-- Every ordered pair against the 27 neighbours (`G` test), unless it is the same point. -/
def disjointOkG (G : Sym3) (sG D : Int) (balls : List Ball) : Bool :=
  balls.all fun b1 => balls.all fun b2 => nbrs.all fun n =>
    (b1.c == b2.c && n == ⟨0, 0, 0⟩) || sepOkG G sG D b1 b2 n

def posOk (b : Ball) : Bool := decide (0 < b.rn ∧ 0 < b.rd)

/-- **Soundness of the finite `G` check**: two distinct members of the periodic family are strictly
`G`-separated (squared form, `(r₁ + r₂)² < Q (x₁ − x₂)`). -/
theorem disjointG_sound {G : Sym3} {sG D mn md : Int} (hsG : 0 < sG) (hD : 0 < D) (hmn : 0 < mn)
    (hmd : 0 < md)
    (hsos : ∀ w : E, ((mn : ℝ) / md) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) ≤ qG G sG w)
    {balls : List Ball} (hcell : balls.all (inCell D) = true) (hpos : balls.all posOk = true)
    (hrad : balls.all (fun b1 => balls.all (fun b2 => radOkG mn md b1 b2)) = true)
    (hdisj : disjointOkG G sG D balls = true)
    {b1 b2 : Ball} (h1 : b1 ∈ balls) (h2 : b2 ∈ balls) (n : V3)
    (hne : ¬ (b1.c = b2.c ∧ n = ⟨0, 0, 0⟩)) :
    ((b1.rn : ℝ) / b1.rd + (b2.rn : ℝ) / b2.rd) ^ 2
      < qG G sG ((D : ℝ)⁻¹ • (sep D b1 b2 n).toE) := by
  have hc1 := List.all_eq_true.mp hcell b1 h1
  have hc2 := List.all_eq_true.mp hcell b2 h2
  have hp1 := List.all_eq_true.mp hpos b1 h1
  have hp2 := List.all_eq_true.mp hpos b2 h2
  simp only [posOk, decide_eq_true_eq] at hp1 hp2
  by_cases hnb : n ∈ nbrs
  · have hall := List.all_eq_true.mp (List.all_eq_true.mp hdisj b1 h1) b2 h2
    have hsep := List.all_eq_true.mp hall n hnb
    simp only [Bool.or_eq_true] at hsep
    rcases hsep with hz | hok
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      exact hne hz
    · exact qG_gt_of_sepOkG hsG hD hp1.1 hp1.2 hp2.1 hp2.2 hok
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp hrad b1 h1) b2 h2
    exact qG_gt_of_far hD hmn hmd hsos hp1.2 hp2.2 hc1 hc2 hnb hr

end
end Horizon
