/-
  **Five balls on a lattice torus with finite horizon** (question Q3 of the joint paper; previous best 6).

  The lattice `Λ = B ℤ³` is given by its Gram matrix `G = Gi / sG` (`Data.lean`); `B` is ANY linear map with
  `BᵀB = G` (`LatBasis Gi sG`).  The scatterers are the five balls of `ballsL` (radii `2109/6250` (twice),
  `7283/25000`, `7781/25000`, `14693/50000`) around `B (D⁻¹ cᵢ + N)`, `N ∈ ℤ³`.  The planar and tail branches run
  on the big subfamily `ballsS` (radius `≥ ρ = 14693/50000`, carried at `ρ`).
-/
import Horizon.LatQ3.Tail
import Horizon.LatQ3.Blocked
import Horizon.LatQ3.Disjoint
import Horizon.LatQ3.Planar
import Horizon.EveryLineG2
import Horizon.ExistsBasis

namespace Horizon.LatQ3

noncomputable section
open Horizon
open scoped RealInnerProductSpace

/-- Containment of `ballsS` in `ballsL`, decided. -/
def subOk : Bool :=
  ballsS.all (fun b => ballsL.any (fun b' => b'.c == b.c && decide (b.rn * b'.rd ≤ b'.rn * b.rd)))

theorem subOk_true : subOk = true := by decide

theorem subBalls : SubBalls ballsS ballsL := by
  intro b hb
  have h := List.all_eq_true.mp subOk_true b hb
  obtain ⟨b', hb', hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hpos : ∀ x ∈ ballsL, 0 < x.rd := by decide
  have hpos' : ∀ x ∈ ballsS, 0 < x.rd := by decide
  refine ⟨b', hb', hc.1, ?_⟩
  have h1 : (0 : ℝ) < b.rd := by exact_mod_cast hpos' b hb
  have h2 : (0 : ℝ) < b'.rd := by exact_mod_cast hpos b' hb'
  rw [div_le_div_iff₀ h1 h2]
  exact_mod_cast hc.2

theorem radS : ∀ b ∈ ballsS, b.rn = 14693 ∧ b.rd = 50000 := by decide
theorem posL : ∀ b ∈ ballsL, 0 < b.rn ∧ 0 < b.rd := by decide
theorem posS : ∀ b ∈ ballsS, 0 < b.rn ∧ 0 < b.rd := by decide
theorem centres_distinct : ∀ b1 ∈ ballsL, ∀ b2 ∈ ballsL, b1.c = b2.c → b1.rn = b2.rn ∧ b1.rd = b2.rd := by decide

theorem dotG_pos (x : V3) (hx : x ≠ ⟨0, 0, 0⟩) : 0 < dotG Gi x x := by
  have h := sos x.toE
  have hq : qG Gi sG x.toE = ((dotG Gi x x : Int) : ℝ) / (sG : ℝ) := by
    have := qG_smul_toE Gi sG 1 (by decide) x
    simpa using this
  rw [hq] at h
  have hsq : (0 : ℝ) < x.toE 0 * x.toE 0 + x.toE 1 * x.toE 1 + x.toE 2 * x.toE 2 := by
    by_contra hcon; push Not at hcon
    apply hx
    have h0 : x.toE 0 = 0 := by nlinarith [mul_self_nonneg (x.toE 0), mul_self_nonneg (x.toE 1), mul_self_nonneg (x.toE 2)]
    have h1 : x.toE 1 = 0 := by nlinarith [mul_self_nonneg (x.toE 0), mul_self_nonneg (x.toE 1), mul_self_nonneg (x.toE 2)]
    have h2 : x.toE 2 = 0 := by nlinarith [mul_self_nonneg (x.toE 0), mul_self_nonneg (x.toE 1), mul_self_nonneg (x.toE 2)]
    simp [V3.toE] at h0 h1 h2
    obtain ⟨a, b, c⟩ := x
    simp only at h0 h1 h2
    simp [h0, h1, h2]
  have hs : (0 : ℝ) < (sG : ℝ) := by exact_mod_cast sG_pos
  have : (0 : ℝ) < ((dotG Gi x x : Int) : ℝ) / (sG : ℝ) := by
    have : (0 : ℝ) < ((1 : Int) : ℝ) / ((2 : Int) : ℝ) * (x.toE 0 * x.toE 0 + x.toE 1 * x.toE 1 + x.toE 2 * x.toE 2) := by
      positivity
    linarith
  rcases (div_pos_iff.mp this) with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact_mod_cast h1
  · exact absurd h2 (not_lt.mpr hs.le)

/-- **Finite horizon with five balls on `ℝ³ / B ℤ³`**, for every `B` with Gram matrix `Gi / sG`. -/
theorem finite_horizon_lat_q3 (L : LatBasis Gi sG) :
    (∀ b₁ ∈ ConfigG L Dl ballsL, ∀ b₂ ∈ ConfigG L Dl ballsL, b₁ ≠ b₂ → b₁.2 + b₂.2 < dist b₁.1 b₂.1)
    ∧ ∀ (q v : E), v ≠ 0 → ∃ b ∈ ConfigG L Dl ballsL, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨b1, hb1, N1, rfl⟩ := hx
    obtain ⟨b2, hb2, N2, rfl⟩ := hy
    have hne' : ¬ (b1.c = b2.c ∧ (⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩ : V3) = ⟨0, 0, 0⟩) := by
      rintro ⟨hc, hN⟩
      apply hne
      have hN' : N1 = N2 := by
        obtain ⟨a, b, c⟩ := N1; obtain ⟨d, e, f⟩ := N2
        simp only [V3.mk.injEq] at hN ⊢; omega
      obtain ⟨hrn, hrd⟩ := centres_distinct b1 hb1 b2 hb2 hc
      rw [hc, hN', hrn, hrd]
    have hG := config_disjointG hb1 hb2 _ hne'
    have hp1 := posL b1 hb1
    have hp2 := posL b2 hb2
    refine L.dist_gt_of_G Dl_pos N1 N2 hG ?_
    have : (0 : ℝ) < b1.rn := by exact_mod_cast hp1.1
    have : (0 : ℝ) < b1.rd := by exact_mod_cast hp1.2
    have : (0 : ℝ) < b2.rn := by exact_mod_cast hp2.1
    have : (0 : ℝ) < b2.rd := by exact_mod_cast hp2.2
    positivity
  · intro q v hv
    exact every_line_blockedG2 cT L sG_pos detGi_pos Dl_pos (by decide) (by decide) (by decide) subBalls
      (fun b hb => by rw [(radS b hb).1, (radS b hb).2]; rfl) posL posS
      (List.getElem_mem (by decide : 0 < ballsS.length)) ldirs_ok rows_all dotG_pos 4 tailbox_ok
      1192453847 1 (by decide) (by decide) madj_sos tailfar_ok (covers L) q v hv

/-- **Such a lattice torus exists** (Cholesky). -/
theorem exists_finite_horizon_lat_q3 : ∃ L : LatBasis Gi sG,
    (∀ b₁ ∈ ConfigG L Dl ballsL, ∀ b₂ ∈ ConfigG L Dl ballsL, b₁ ≠ b₂ → b₁.2 + b₂.2 < dist b₁.1 b₂.1)
    ∧ ∀ (q v : E), v ≠ 0 → ∃ b ∈ ConfigG L Dl ballsL, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  obtain ⟨L⟩ := exists_latBasis Gi sG (by decide) (by decide) (by decide) (by decide)
  exact ⟨L, finite_horizon_lat_q3 L⟩

example : ballsL.length = 5 := by decide

end
end Horizon.LatQ3

#print axioms Horizon.LatQ3.finite_horizon_lat_q3
#print axioms Horizon.LatQ3.exists_finite_horizon_lat_q3
