/-
  The density table, assembled.

  The 91 per-chunk `decide`s live in the `DenseData*` modules, one each: all 91 in a single module
  reached 5 GB without finishing.  `DenseDefs.lean` carries what they check.
-/
import Horizon.DenseData

namespace Horizon

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- **All 1813 normals, all 300 residues.** -/
theorem dense_ok : denseChunks.all denseOn = true := by
  simp only [denseChunks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨denseChunk0_ok, denseChunk1_ok, denseChunk2_ok, denseChunk3_ok, denseChunk4_ok, denseChunk5_ok, denseChunk6_ok, denseChunk7_ok, denseChunk8_ok, denseChunk9_ok, denseChunk10_ok, denseChunk11_ok, denseChunk12_ok, denseChunk13_ok, denseChunk14_ok, denseChunk15_ok, denseChunk16_ok, denseChunk17_ok, denseChunk18_ok, denseChunk19_ok, denseChunk20_ok, denseChunk21_ok, denseChunk22_ok, denseChunk23_ok, denseChunk24_ok, denseChunk25_ok, denseChunk26_ok, denseChunk27_ok, denseChunk28_ok, denseChunk29_ok, denseChunk30_ok, denseChunk31_ok, denseChunk32_ok, denseChunk33_ok, denseChunk34_ok, denseChunk35_ok, denseChunk36_ok, denseChunk37_ok, denseChunk38_ok, denseChunk39_ok, denseChunk40_ok, denseChunk41_ok, denseChunk42_ok, denseChunk43_ok, denseChunk44_ok, denseChunk45_ok, denseChunk46_ok, denseChunk47_ok, denseChunk48_ok, denseChunk49_ok, denseChunk50_ok, denseChunk51_ok, denseChunk52_ok, denseChunk53_ok, denseChunk54_ok, denseChunk55_ok, denseChunk56_ok, denseChunk57_ok, denseChunk58_ok, denseChunk59_ok, denseChunk60_ok, denseChunk61_ok, denseChunk62_ok, denseChunk63_ok, denseChunk64_ok, denseChunk65_ok, denseChunk66_ok, denseChunk67_ok, denseChunk68_ok, denseChunk69_ok, denseChunk70_ok, denseChunk71_ok, denseChunk72_ok, denseChunk73_ok, denseChunk74_ok, denseChunk75_ok, denseChunk76_ok, denseChunk77_ok, denseChunk78_ok, denseChunk79_ok, denseChunk80_ok, denseChunk81_ok, denseChunk82_ok, denseChunk83_ok, denseChunk84_ok, denseChunk85_ok, denseChunk86_ok, denseChunk87_ok, denseChunk88_ok, denseChunk89_ok, denseChunk90_ok⟩

#print axioms dense_ok

end Horizon
