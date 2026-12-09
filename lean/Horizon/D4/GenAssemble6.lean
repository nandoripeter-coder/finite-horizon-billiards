/-
  `GenAssemble` with the auxiliary big balls written over the radius denominator 10^6 (as the 774-ball
  skeleton `SkelT774.balls` lists them): `B0m, B1m` are `B0g, B1g` with radius 499900 / 1000000.
-/
import Horizon.D4.GenAssemble

namespace Horizon.D4

noncomputable section
open scoped RealInnerProductSpace

def B0m : Ball := ⟨⟨0, 0, 0, 0⟩, 499900, 1000000⟩
def B1m : Ball := ⟨⟨1500000, 1500000, 1500000, 1500000⟩, 499900, 1000000⟩

lemma config96_sub6 {skel : List Ball} (h0 : B0m ∈ skel) (h1 : B1m ∈ skel) :
    Config 96 [B0, B1] ⊆ Config DG skel := by
  rintro x ⟨b, hb, n, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨B0m, h0, n, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, by simp [B0, B0m]; norm_num⟩
    ext i; fin_cases i <;> simp [cen, B0, B0m, V4.toE, DG]
  · refine ⟨B1m, h1, n, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, by simp [B1, B1m]; norm_num⟩
    ext i; fin_cases i <;> simp [cen, B1, B1m, V4.toE, DG] <;> norm_num

theorem skeletonReduction_ofG6 {skel : List Ball} {dirs : List Dir} (h0 : B0m ∈ skel) (h1 : B1m ∈ skel)
    (hrest : ReductionRest DG skel dirs) : SkeletonReduction DG skel dirs := by
  intro q v hv hnp
  by_cases hr : IntRankLeOne v
  · obtain ⟨x, hx, t, ht⟩ := skel_rank_le_one (B := [B0, B1]) (by simp) (by simp) hv hr q
    exact ⟨x, config96_sub6 h0 h1 hx, t, ht⟩
  · exact hrest q v hv hr hnp

end

end Horizon.D4
