/-
  Tying the lookup tree to the certificate.

  `KeysData{i}.lean` ties each of the 226 subtrees to the certificate's own `dT0_i` module by a
  `decide` over 1000 directions.  What is left here is to match the two 226-fold concatenations,
  which is rewriting on 226 opaque names -- no evaluation, and so no repeat of the OOM that killed
  the one-shot `decide` over all of `dirsFull`.

  From then on a tree hit produces a listed direction, and `MeetsIdxEq.meetsIdx_eq` blocks it.
-/
import Horizon.KeysData
import Horizon.FullEq

namespace Horizon

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem keys_eq : dirsFull.map Dir.p = toListKT keyTree := by
  simp only [dirsFull, dT3_0, dT2_0, dT2_1, dT2_2, dT1_0, dT1_1, dT1_2, dT1_3, dT1_4, dT1_5, dT1_6, dT1_7, dT1_8, dT1_9, dT1_10, dT1_11, dT1_12, dT1_13, dT1_14, dT1_15, dT1_16, dT1_17, dT1_18, dT1_19, dT1_20, dT1_21, dT1_22, List.map_append,
    kt0_eq, kt1_eq, kt2_eq, kt3_eq, kt4_eq, kt5_eq, kt6_eq, kt7_eq, kt8_eq, kt9_eq, kt10_eq, kt11_eq, kt12_eq, kt13_eq, kt14_eq, kt15_eq, kt16_eq, kt17_eq, kt18_eq, kt19_eq, kt20_eq, kt21_eq, kt22_eq, kt23_eq, kt24_eq, kt25_eq, kt26_eq, kt27_eq, kt28_eq, kt29_eq, kt30_eq, kt31_eq, kt32_eq, kt33_eq, kt34_eq, kt35_eq, kt36_eq, kt37_eq, kt38_eq, kt39_eq, kt40_eq, kt41_eq, kt42_eq, kt43_eq, kt44_eq, kt45_eq, kt46_eq, kt47_eq, kt48_eq, kt49_eq, kt50_eq, kt51_eq, kt52_eq, kt53_eq, kt54_eq, kt55_eq, kt56_eq, kt57_eq, kt58_eq, kt59_eq, kt60_eq, kt61_eq, kt62_eq, kt63_eq, kt64_eq, kt65_eq, kt66_eq, kt67_eq, kt68_eq, kt69_eq, kt70_eq, kt71_eq, kt72_eq, kt73_eq, kt74_eq, kt75_eq, kt76_eq, kt77_eq, kt78_eq, kt79_eq, kt80_eq, kt81_eq, kt82_eq, kt83_eq, kt84_eq, kt85_eq, kt86_eq, kt87_eq, kt88_eq, kt89_eq, kt90_eq, kt91_eq, kt92_eq, kt93_eq, kt94_eq, kt95_eq, kt96_eq, kt97_eq, kt98_eq, kt99_eq, kt100_eq, kt101_eq, kt102_eq, kt103_eq, kt104_eq, kt105_eq, kt106_eq, kt107_eq, kt108_eq, kt109_eq, kt110_eq, kt111_eq, kt112_eq, kt113_eq, kt114_eq, kt115_eq, kt116_eq, kt117_eq, kt118_eq, kt119_eq, kt120_eq, kt121_eq, kt122_eq, kt123_eq, kt124_eq, kt125_eq, kt126_eq, kt127_eq, kt128_eq, kt129_eq, kt130_eq, kt131_eq, kt132_eq, kt133_eq, kt134_eq, kt135_eq, kt136_eq, kt137_eq, kt138_eq, kt139_eq, kt140_eq, kt141_eq, kt142_eq, kt143_eq, kt144_eq, kt145_eq, kt146_eq, kt147_eq, kt148_eq, kt149_eq, kt150_eq, kt151_eq, kt152_eq, kt153_eq, kt154_eq, kt155_eq, kt156_eq, kt157_eq, kt158_eq, kt159_eq, kt160_eq, kt161_eq, kt162_eq, kt163_eq, kt164_eq, kt165_eq, kt166_eq, kt167_eq, kt168_eq, kt169_eq, kt170_eq, kt171_eq, kt172_eq, kt173_eq, kt174_eq, kt175_eq, kt176_eq, kt177_eq, kt178_eq, kt179_eq, kt180_eq, kt181_eq, kt182_eq, kt183_eq, kt184_eq, kt185_eq, kt186_eq, kt187_eq, kt188_eq, kt189_eq, kt190_eq, kt191_eq, kt192_eq, kt193_eq, kt194_eq, kt195_eq, kt196_eq, kt197_eq, kt198_eq, kt199_eq, kt200_eq, kt201_eq, kt202_eq, kt203_eq, kt204_eq, kt205_eq, kt206_eq, kt207_eq, kt208_eq, kt209_eq, kt210_eq, kt211_eq, kt212_eq, kt213_eq, kt214_eq, kt215_eq, kt216_eq, kt217_eq, kt218_eq, kt219_eq, kt220_eq, kt221_eq, kt222_eq, kt223_eq, kt224_eq, kt225_eq, keyTree, toListKT, List.append_assoc]

/-- A tree hit is a direction the certificate covers. -/
theorem mem_dirsFull_of_lookup {p : V3} (h : lookupKT keyTree p = true) :
    ∃ d ∈ dirsFull, d.p = p := by
  have hm := lookupKT_sound keyTree p h
  rw [← keys_eq] at hm
  obtain ⟨d, hd, hdp⟩ := List.mem_map.1 hm
  exact ⟨d, hd, hdp⟩

#print axioms keys_eq

end Horizon
