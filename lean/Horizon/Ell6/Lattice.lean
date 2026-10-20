/-
  **Finite horizon with six balls on `ℝ³/Λ`**, `Λ = B ℤ³` the face-centred cubic lattice (Corollary 4.4 of the
  paper).  The family `Lat` consists of the balls of radius `e.rn / e.rd` centred at `B (Dn⁻¹ e.c) + B n`,
  `e ∈ ells`, `n ∈ ℤ³`, i.e. the six balls about `B cᵢ` and all their `Λ`-translates.  It is exactly the 24-ball
  configuration of `Horizon.Fcc24` (by `Ell6.fwd` and `Ell6.bwd`), so `Fcc24.finite_horizon_fcc24` applies.

  Also **Theorem 4.3 for the closed ellipsoids** (`finite_horizon_ell6_closed`): `Ell6.finite_horizon_ell6`
  states disjointness of the open ellipsoids; the closed ones are disjoint by the strict inequality of
  `Fcc24.config_disjoint_fcc24`, and a line meeting an open ellipsoid meets the closed one.
-/
import Horizon.Ell6.Main

namespace Horizon.Ell6

noncomputable section

/-- The six balls about `B cᵢ` and their `Λ`-translates, as pairs (centre, radius). -/
def Lat : Set (E × ℝ) :=
  {b | ∃ e ∈ ells, ∃ n : V3, b = (Bmap ((Dn : ℝ)⁻¹ • e.c.toE) + Bmap n.toE, (e.rn : ℝ) / e.rd)}

/-- The `Λ`-periodic family of six balls is the `ℤ³`-periodic family of 24 balls. -/
lemma Lat_eq : Lat = Config Fcc24.Deq Fcc24.ballsB := by
  ext b
  constructor
  · rintro ⟨e, he, n, rfl⟩
    rw [← Bmap_add]; exact fwd e he n
  · intro hb
    obtain ⟨e, he, n, rfl⟩ := bwd b hb
    exact ⟨e, he, n, by rw [cen, Bmap_add]⟩

/-- **Finite horizon with six balls on `ℝ³/Λ`.**  The closed balls of `Lat` are pairwise disjoint, and every line
of `ℝ³` meets one of them. -/
theorem finite_horizon_lat6 :
    (∀ b₁ ∈ Lat, ∀ b₂ ∈ Lat, b₁ ≠ b₂ → b₁.2 + b₂.2 < dist b₁.1 b₂.1)
    ∧ ∀ (q : E) (v : E), v ≠ 0 → ∃ b ∈ Lat, ∃ t : ℝ, dist (q + t • v) b.1 < b.2 := by
  rw [Lat_eq]; exact Fcc24.finite_horizon_fcc24

/-- The closed ellipsoid `{x | ‖B (x − cen e n)‖ ≤ e.rn / e.rd}`. -/
def EllC (e : Ball) (n : V3) : Set E := {x | ‖Bmap (x - cen e n)‖ ≤ (e.rn : ℝ) / e.rd}

/-- **Finite horizon with six closed ellipsoids.**  The closed ellipsoids `EllC e n` (`e ∈ ells`, `n ∈ ℤ³`) are
pairwise disjoint, and every line of `ℝ³` meets one of them. -/
theorem finite_horizon_ell6_closed :
    (∀ e₁ ∈ ells, ∀ e₂ ∈ ells, ∀ n₁ n₂ : V3, (e₁, n₁) ≠ (e₂, n₂) → Disjoint (EllC e₁ n₁) (EllC e₂ n₂))
    ∧ ∀ (q v : E), v ≠ 0 → ∃ e ∈ ells, ∃ n : V3, ∃ t : ℝ, q + t • v ∈ EllC e n := by
  refine ⟨fun e₁ h₁ e₂ h₂ n₁ n₂ hne => ?_, fun q v hv => ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have hb : (Bmap (cen e₁ n₁), (e₁.rn : ℝ) / e₁.rd) ≠ (Bmap (cen e₂ n₂), (e₂.rn : ℝ) / e₂.rd) := by
      intro h; apply hne
      obtain ⟨he, hn⟩ := cen_inj h₁ h₂ (Bmap_injective (Prod.ext_iff.mp h).1)
      rw [he, hn]
    have hd := Fcc24.config_disjoint_fcc24 (fwd e₁ h₁ n₁) (fwd e₂ h₂ n₂) hb
    simp only at hd
    have t1 : dist (Bmap x) (Bmap (cen e₁ n₁)) ≤ (e₁.rn : ℝ) / e₁.rd := by
      rw [dist_eq_norm, ← Bmap_sub]; exact hx1
    have t2 : dist (Bmap x) (Bmap (cen e₂ n₂)) ≤ (e₂.rn : ℝ) / e₂.rd := by
      rw [dist_eq_norm, ← Bmap_sub]; exact hx2
    have tri := dist_triangle_left (Bmap (cen e₁ n₁)) (Bmap (cen e₂ n₂)) (Bmap x)
    linarith
  · obtain ⟨e, he, n, t, ht⟩ := no_free_line_ell6 q hv
    refine ⟨e, he, n, t, ?_⟩
    show ‖Bmap (q + t • v - cen e n)‖ ≤ (e.rn : ℝ) / e.rd
    exact le_of_lt ht

example : ells.length = 6 := by decide

#print axioms finite_horizon_lat6
#print axioms finite_horizon_ell6_closed

end
end Horizon.Ell6
