/-
  d = 4: from certified directions to every line, modulo the reduction.

  `finite_horizon_of`: if
    * every direction `d ∈ dirs` passes `checkDir` on the table,
    * the skeleton's balls are balls of the table, and
    * `SkeletonReduction skel dirs` holds -- every line whose direction is NOT parallel to one of the
      certified directions meets a ball of the (8-ball) skeleton,
  then every line of ℝ⁴ meets a ball of the table.

  `SkeletonReduction` is the rank split of Section 4.5 of the paper, applied to the D4*+6 skeleton:
  hyperplanes, planes, the dual-flag bound and the census.  It is stated here as a hypothesis;
  `D4/Final2.lean` proves it for the skeleton, and `D4/T981/Final.lean` puts the two together.
-/

import Horizon.D4.Sound
import Horizon.D4.Disjoint

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

/-- **The reduction, as a hypothesis**: lines not parallel to a certified direction are blocked by
the skeleton. -/
def SkeletonReduction (D : Int) (skel : List Ball) (dirs : List Dir) : Prop :=
  ∀ q v : E, v ≠ 0 → (∀ d ∈ dirs, ∀ c : ℝ, v ≠ c • d.p.toE) →
    ∃ x ∈ Config D skel, ∃ t : ℝ, dist (q + t • v) x.1 < x.2

lemma config_mono {D : Int} {skel balls : List Ball} (h : ∀ b ∈ skel, b ∈ balls) :
    Config D skel ⊆ Config D balls := by
  rintro x ⟨b, hb, n, rfl⟩
  exact ⟨b, h b hb, n, rfl⟩

/-- A skeleton given by indices into the table is a sub-list of the table. -/
lemma mem_of_idx {balls : List Ball} {idx : List Nat} {b : Ball}
    (h : b ∈ idx.filterMap (fun i => balls[i]?)) : b ∈ balls := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 h
  exact List.mem_of_getElem? hi

/-- Positivity of radii and denominators, from the disjointness side condition. -/
lemma pos_of_smallOk {balls : List Ball} (h : smallOk balls = true) :
    ∀ b ∈ balls, 0 < b.rd ∧ 0 ≤ b.rn := by
  simp only [smallOk, List.all_eq_true, decide_eq_true_eq] at h
  exact fun b hb => ⟨(h b hb).1, (h b hb).2.1⟩

/-- **Every line meets a ball**, given the certified directions and the reduction. -/
theorem finite_horizon_of {D : Int} (hD : 0 < D) {balls skel : List Ball} {dirs : List Dir}
    (hb : ∀ b ∈ balls, 0 < b.rd ∧ 0 ≤ b.rn)
    (hcert : ∀ d ∈ dirs, 0 < dot d.p d.p ∧ checkDir D balls d = true)
    (hsk : ∀ b ∈ skel, b ∈ balls) (hred : SkeletonReduction D skel dirs)
    (q v : E) (hv : v ≠ 0) :
    ∃ x ∈ Config D balls, ∃ t : ℝ, dist (q + t • v) x.1 < x.2 := by
  by_cases hpar : ∃ d ∈ dirs, ∃ c : ℝ, v = c • d.p.toE
  · obtain ⟨d, hd, c, rfl⟩ := hpar
    have hc : c ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨x, hx, t, ht⟩ := checkDir_sound hD hb (hcert d hd).1 (hcert d hd).2 q
    refine ⟨x, hx, t / c, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ t hc]
  · push_neg at hpar
    obtain ⟨x, hx, t, ht⟩ := hred q v hv hpar
    exact ⟨x, config_mono hsk hx, t, ht⟩

end

end Horizon.D4
