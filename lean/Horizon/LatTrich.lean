/-
  The trichotomy for a general lattice, in LATTICE coordinates.  `Ψ = L.ofE` maps lattice coordinates to
  physical space (`Ψ x = x₀ b₁ + x₁ b₂ + x₂ b₃`); it is linear, onto (Cramer, `det B ≠ 0`), sends `ℤ³` onto
  `Λ`, and `‖Ψ x‖² = Q x = xᵀ G x`.  The closure of `ℤ³ + ℝ w` is metric-free, so the Kronecker/hull lemmas
  of the `ℤ³` development apply verbatim to the direction `w = Ψ⁻¹ v`; only the last step -- "close in the
  `G`-norm, hence inside the ball" -- uses `Ψ`.

  This file: the transport facts and the totally irrational branch.
-/
import Horizon.GeometryG
import Horizon.LatDisjoint
import Horizon.Reduction

namespace Horizon

noncomputable section
open scoped RealInnerProductSpace
open Kronecker

variable {G : Sym3} {sG : Int} (L : LatBasis G sG)

lemma LatBasis.ofE_add (x y : E) : L.ofE (x + y) = L.ofE x + L.ofE y := by
  simp only [LatBasis.ofE, PiLp.add_apply, add_smul]; abel

lemma LatBasis.ofE_sub (x y : E) : L.ofE (x - y) = L.ofE x - L.ofE y := by
  simp only [LatBasis.ofE, PiLp.sub_apply, sub_smul]; abel

lemma LatBasis.ofE_smul (t : ℝ) (x : E) : L.ofE (t • x) = t • L.ofE x := by
  simp only [LatBasis.ofE, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add]

/-- `‖Ψ x‖ ≤ (‖b₁‖ + ‖b₂‖ + ‖b₃‖) ‖x‖`. -/
lemma LatBasis.norm_ofE_le (x : E) :
    ‖L.ofE x‖ ≤ (‖L.b1‖ + ‖L.b2‖ + ‖L.b3‖) * ‖x‖ := by
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  calc ‖L.ofE x‖ ≤ ‖x 0 • L.b1‖ + ‖x 1 • L.b2‖ + ‖x 2 • L.b3‖ := by
        simp only [LatBasis.ofE]; exact (norm_add₃_le)
    _ = |x 0| * ‖L.b1‖ + |x 1| * ‖L.b2‖ + |x 2| * ‖L.b3‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x‖ * ‖L.b1‖ + ‖x‖ * ‖L.b2‖ + ‖x‖ * ‖L.b3‖ := by
        gcongr <;> exact hx _
    _ = (‖L.b1‖ + ‖L.b2‖ + ‖L.b3‖) * ‖x‖ := by ring

/-- `Ψ` is onto: every physical point has lattice coordinates (Cramer with `b₁, b₂, b₃`). -/
lemma LatBasis.ofE_surj (hdB : dete L.b1 L.b2 L.b3 ≠ 0) (z : E) : ∃ x : E, L.ofE x = z := by
  refine ⟨WithLp.toLp 2 ![dete z L.b2 L.b3 / dete L.b1 L.b2 L.b3, dete L.b1 z L.b3 / dete L.b1 L.b2 L.b3,
    dete L.b1 L.b2 z / dete L.b1 L.b2 L.b3], ?_⟩
  conv_rhs => rw [cramer hdB z]
  simp [LatBasis.ofE]

/-- **Totally irrational branch, lattice coordinates.**  If no nonzero integer vector is orthogonal (in
coordinates) to `w`, every line `Ψ y₀ + t Ψ w` meets a translate of any single ball. -/
theorem line_meets_of_irrationalG {D : Int} (hD : 0 < D) {balls : List Ball} {bl : Ball}
    (hbl : bl ∈ balls) (hr : 0 < (bl.rn : ℝ) / bl.rd)
    {w : E} (hirr : ∀ m : Fin 3 → Int, (∑ i, (m i : ℝ) * w i) = 0 → m = 0) (y₀ : E) :
    ∃ b ∈ ConfigG L D balls, ∃ t : ℝ, dist (L.ofE y₀ + t • L.ofE w) b.1 < b.2 := by
  set z : E := (D : ℝ)⁻¹ • bl.c.toE with hz
  set r : ℝ := (bl.rn : ℝ) / bl.rd with hrdef
  set K : ℝ := ‖L.b1‖ + ‖L.b2‖ + ‖L.b3‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hdense := Kronecker.dense_lineGroup w hirr
  obtain ⟨u, hu, hmem⟩ := (Metric.dense_iff.1 hdense) (y₀ - z) (r / K) (by positivity)
  obtain ⟨m, t, hmt⟩ := hmem
  set N : V3 := V3.ofFin m with hN
  have hu' : u = N.toE + t • w := by ext i; simpa [hN] using hmt i
  refine ⟨(L.ofE z + L.e N, r), ⟨bl, hbl, N, by simp [hz, hrdef]⟩, -t, ?_⟩
  have hkey : L.ofE y₀ + (-t) • L.ofE w - (L.ofE z + L.e N) = L.ofE ((y₀ - z) - u) := by
    rw [hu', ← L.ofE_toE N]; simp only [L.ofE_sub, L.ofE_add, L.ofE_smul]; module
  rw [dist_eq_norm, hkey]
  have h1 : ‖(y₀ - z) - u‖ < r / K := by rw [← dist_eq_norm, dist_comm]; exact hu
  calc ‖L.ofE ((y₀ - z) - u)‖ ≤ (‖L.b1‖ + ‖L.b2‖ + ‖L.b3‖) * ‖(y₀ - z) - u‖ := L.norm_ofE_le _
    _ ≤ K * ‖(y₀ - z) - u‖ := by gcongr; linarith
    _ < K * (r / K) := by gcongr
    _ = r := by field_simp

/-! ### The planar branch -/

/-- Cross product in `E`. -/
def crossE (a b : E) : E :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The physical dual vector of the integer functional `m`: `⟪dualN m, Ψ x⟫ = m · x`. -/
def LatBasis.dualN (L : LatBasis G sG) (m : V3) : E :=
  (dete L.b1 L.b2 L.b3)⁻¹ • ((m.x : ℝ) • crossE L.b2 L.b3 + (m.y : ℝ) • crossE L.b3 L.b1
    + (m.z : ℝ) • crossE L.b1 L.b2)

lemma LatBasis.inner_dualN (hdB : dete L.b1 L.b2 L.b3 ≠ 0) (m : V3) (x : E) :
    ⟪L.dualN m, L.ofE x⟫ = (m.x : ℝ) * x 0 + (m.y : ℝ) * x 1 + (m.z : ℝ) * x 2 := by
  have key : ⟪(m.x : ℝ) • crossE L.b2 L.b3 + (m.y : ℝ) • crossE L.b3 L.b1 + (m.z : ℝ) • crossE L.b1 L.b2,
      L.ofE x⟫ = dete L.b1 L.b2 L.b3 * ((m.x : ℝ) * x 0 + (m.y : ℝ) * x 1 + (m.z : ℝ) * x 2) := by
    simp only [LatBasis.ofE, crossE, dete, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  rw [LatBasis.dualN, real_inner_smul_left, key]
  field_simp

lemma LatBasis.dualN_ne_zero (hdB : dete L.b1 L.b2 L.b3 ≠ 0) {m : V3} (hm : m ≠ ⟨0, 0, 0⟩) :
    L.dualN m ≠ 0 := by
  intro h0
  have h := fun x => L.inner_dualN hdB m x
  simp only [h0, inner_zero_left] at h
  apply hm
  have hx := h (WithLp.toLp 2 ![1, 0, 0]); have hy := h (WithLp.toLp 2 ![0, 1, 0])
  have hz := h (WithLp.toLp 2 ![0, 0, 1])
  simp at hx hy hz
  obtain ⟨a, b, c⟩ := m
  simp only [V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> [exact_mod_cast hx.symm; exact_mod_cast hy.symm; exact_mod_cast hz.symm]

/-- **Planar branch, lattice coordinates.**  `w` is orthogonal (in coordinates) to the nonzero integer `m`
but not a multiple of an integer vector; if the heights `m · (D⁻¹ c + N)` cover every real `s` within
`r ‖dualN m‖`, every line `Ψ y₀ + t Ψ w` meets a ball. -/
theorem line_meets_of_planarG (hdB : dete L.b1 L.b2 L.b3 ≠ 0) {D : Int} {balls : List Ball}
    {w : E} (hw : w ≠ 0)
    (hirr : ¬ ∃ (p : V3) (c : ℝ), p ≠ ⟨0, 0, 0⟩ ∧ w = c • p.toE)
    {m : V3} (hm : m ≠ ⟨0, 0, 0⟩) (hperp : ⟪m.toE, w⟫ = 0)
    (hcov : ∀ s : ℝ, ∃ bl ∈ balls, ∃ N₀ : V3,
        |s - ⟪L.dualN m, L.ofE ((D : ℝ)⁻¹ • bl.c.toE) + L.e N₀⟫| < ((bl.rn : ℝ) / bl.rd) * ‖L.dualN m‖)
    (y₀ : E) :
    ∃ b ∈ ConfigG L D balls, ∃ t : ℝ, dist (L.ofE y₀ + t • L.ofE w) b.1 < b.2 := by
  have hww : ⟪w, w⟫ ≠ 0 := fun h => hw (inner_self_eq_zero.1 h)
  have hmE : m.toE ≠ 0 := fun h => hm (toE_eq_zero h)
  have hV := lineSpan_hull_eq hw hirr hmE hperp
  set n : E := L.dualN m with hn
  have hn0 : n ≠ 0 := L.dualN_ne_zero hdB hm
  obtain ⟨bl, hbl, N₀, hN₀⟩ := hcov ⟪n, L.ofE y₀⟫
  set z : E := (D : ℝ)⁻¹ • bl.c.toE with hz
  set r : ℝ := (bl.rn : ℝ) / bl.rd with hr
  set nn : ℝ := ‖n‖ with hnn
  have hnn0 : 0 < nn := norm_pos_iff.2 hn0
  have hnn2 : ⟪n, n⟫ = nn ^ 2 := real_inner_self_eq_norm_sq _
  set P : E := L.ofE y₀ - (L.ofE z + L.e N₀) with hP
  set c : ℝ := ⟪P, n⟫ / nn ^ 2 with hc
  have hcb : |c| * nn < r := by
    have h1 : |⟪P, n⟫| < r * nn := by
      rw [hP, real_inner_comm, inner_sub_right]; exact hN₀
    have h2 : |c| * nn = |⟪P, n⟫| / nn := by
      rw [hc, abs_div, abs_of_pos (by positivity : (0:ℝ) < nn ^ 2)]; field_simp
    rw [h2, div_lt_iff₀ hnn0]; linarith
  -- the remainder, pulled back to lattice coordinates, is orthogonal to m
  obtain ⟨x, hx⟩ := L.ofE_surj hdB (P - c • n)
  have hxm : ⟪m.toE, x⟫ = 0 := by
    have h := L.inner_dualN hdB m x
    rw [hx, inner_sub_right, real_inner_smul_right, hnn2, real_inner_comm, hc] at h
    have : ⟪m.toE, x⟫ = (m.x : ℝ) * x 0 + (m.y : ℝ) * x 1 + (m.z : ℝ) * x 2 := by
      simp [V3.toE, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [this, ← h]; field_simp; ring
  -- approximate x by the line group, in coordinates
  set x' : E := projP w x with hx'
  have hx'w : ⟪x', w⟫ = 0 := by rw [real_inner_comm]; exact inner_projP_left w x
  have hx'V : x' ∈ lineSpan (hull w) := by
    rw [hV]
    refine (Submodule.mem_orthogonal _ _).2 (fun u hu => ?_)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [real_inner_smul_left, hx', real_inner_comm, inner_projP_right hperp, real_inner_comm, hxm, mul_zero]
  set K : ℝ := ‖L.b1‖ + ‖L.b2‖ + ‖L.b3‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hgap : 0 < (r - |c| * nn) / K := by apply div_pos <;> linarith
  obtain ⟨N₁, hN₁⟩ := exists_approx hww hx'V hx'w hgap
  set lam : ℝ := ⟪x - N₁.toE, w⟫ / ⟪w, w⟫ with hlam
  have hproj : projP w (x - N₁.toE) = x - N₁.toE - lam • w := by simp [projP, hlam]
  refine ⟨(L.ofE z + L.e (V3.add N₀ N₁), r), ⟨bl, hbl, V3.add N₀ N₁, by simp [hz, hr]⟩, -lam, ?_⟩
  have hsplit : L.ofE y₀ + (-lam) • L.ofE w - (L.ofE z + L.e (V3.add N₀ N₁))
      = c • n + L.ofE (x - N₁.toE - lam • w) := by
    rw [L.e_add, ← L.ofE_toE N₁]
    simp only [L.ofE_sub, L.ofE_smul]
    rw [hx]
    simp only [hP]; module
  rw [dist_eq_norm, hsplit]
  have hsmall : ‖x - N₁.toE - lam • w‖ < (r - |c| * nn) / K := by
    rw [← hproj, projP_sub]; exact hN₁
  calc ‖c • n + L.ofE (x - N₁.toE - lam • w)‖
      ≤ ‖c • n‖ + ‖L.ofE (x - N₁.toE - lam • w)‖ := norm_add_le _ _
    _ ≤ |c| * nn + K * ‖x - N₁.toE - lam • w‖ := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs]
        · calc ‖L.ofE (x - N₁.toE - lam • w)‖ ≤ (‖L.b1‖ + ‖L.b2‖ + ‖L.b3‖) * ‖x - N₁.toE - lam • w‖ :=
                L.norm_ofE_le _
            _ ≤ K * ‖x - N₁.toE - lam • w‖ := by gcongr; linarith
    _ < |c| * nn + K * ((r - |c| * nn) / K) := by gcongr
    _ = r := by field_simp; ring

end
end Horizon
