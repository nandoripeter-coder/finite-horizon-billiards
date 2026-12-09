/-
  **Seven equal balls on a lattice torus with finite horizon** (question Q4 of the joint paper; previous best 8).

  The lattice `Λ = B ℤ³` is given by its Gram matrix `G = Gi / sG` (`Data.lean`); `B` is ANY linear map with
  `BᵀB = G`, presented by its columns `b₁, b₂, b₃` (`LatBasis Gi sG`).  The scatterers are the balls of radius
  `279/1000` around `B (D⁻¹ cᵢ + N)`, `N ∈ ℤ³`, for the seven centres `cᵢ` of `Data.lean`.
-/
import Horizon.LatEq7.Tail
import Horizon.LatEq7.Blocked
import Horizon.LatEq7.Disjoint
import Horizon.LatEq7.Planar
import Horizon.ExistsBasis

namespace Horizon.LatEq7

noncomputable section
open Horizon
open scoped RealInnerProductSpace

theorem balls_rad : ∀ b ∈ ballsL, b.rn = 279 ∧ b.rd = 1000 := by decide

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
  have := (div_pos_iff.mp this)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact_mod_cast h1
  · exact absurd h2 (not_lt.mpr hs.le)

/-- **Finite horizon with seven equal balls on `ℝ³ / B ℤ³`**, for every `B` with Gram matrix `Gi / sG`:
the scatterers are pairwise disjoint and every line of `ℝ³` meets one of them. -/
theorem finite_horizon_lat_eq7 (L : LatBasis Gi sG) :
    (∀ b₁ ∈ ConfigG L Dl ballsL, ∀ b₂ ∈ ConfigG L Dl ballsL, b₁ ≠ b₂ → b₁.2 + b₂.2 < dist b₁.1 b₂.1)
    ∧ ∀ (q v : E), v ≠ 0 → ∃ b ∈ ConfigG L Dl ballsL, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨b1, hb1, N1, rfl⟩ := hx
    obtain ⟨b2, hb2, N2, rfl⟩ := hy
    have hr1 := balls_rad b1 hb1
    have hr2 := balls_rad b2 hb2
    have hne' : ¬ (b1.c = b2.c ∧ (⟨N2.x - N1.x, N2.y - N1.y, N2.z - N1.z⟩ : V3) = ⟨0, 0, 0⟩) := by
      rintro ⟨hc, hN⟩
      apply hne
      have hN' : N1 = N2 := by
        obtain ⟨a, b, c⟩ := N1; obtain ⟨d, e, f⟩ := N2
        simp only [V3.mk.injEq] at hN ⊢; omega
      rw [hc, hN', hr1.1, hr1.2, hr2.1, hr2.2]
    have hG := config_disjointG hb1 hb2 _ hne'
    refine L.dist_gt_of_G Dl_pos N1 N2 hG ?_
    rw [hr1.1, hr1.2, hr2.1, hr2.2]; norm_num
  · intro q v hv
    exact every_line_blockedG cT L sG_pos detGi_pos Dl_pos (by decide) (by decide) (by decide)
      (fun b hb => by rw [(balls_rad b hb).1, (balls_rad b hb).2]; rfl) balls_pos
      (List.getElem_mem (by decide : 0 < ballsL.length)) ldirs_ok rows_all dotG_pos 3 tailbox_ok
      2959367 1 (by decide) (by decide) madj_sos tailfar_ok (covers L) q v hv

/-- **Non-vacuity / the existence statement Q4 needs**: such a lattice torus EXISTS.  There is a lattice
`Λ = B ℤ³ ⊂ ℝ³` (Gram matrix `Gi / sG`, columns given by Cholesky) carrying seven disjoint balls of radius
`279/1000` with no free line. -/
theorem exists_finite_horizon_lat_eq7 : ∃ L : LatBasis Gi sG,
    (∀ b₁ ∈ ConfigG L Dl ballsL, ∀ b₂ ∈ ConfigG L Dl ballsL, b₁ ≠ b₂ → b₁.2 + b₂.2 < dist b₁.1 b₂.1)
    ∧ ∀ (q v : E), v ≠ 0 → ∃ b ∈ ConfigG L Dl ballsL, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  obtain ⟨L⟩ := exists_latBasis Gi sG (by decide) (by decide) (by decide) (by decide)
  exact ⟨L, finite_horizon_lat_eq7 L⟩

example : ballsL.length = 7 := by decide

end
end Horizon.LatEq7

#print axioms Horizon.LatEq7.finite_horizon_lat_eq7
#print axioms Horizon.LatEq7.exists_finite_horizon_lat_eq7
