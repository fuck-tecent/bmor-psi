import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows1
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows2
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows3
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.Rows4
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.WheelCert

noncomputable section

namespace F260
namespace F260Rows
noncomputable section
open HistSieve RowSieve PackedWord Comp CompSlice

noncomputable def allRows234 : List (List (List Nat)) := [
  rg0_v.getD [],
  rg1_v.getD [],
  rg2_v.getD [],
  rg3_v.getD [],
  rg4_v.getD [],
  rg5_v.getD [],
  rg6_v.getD [],
  rg7_v.getD [],
  rg8_v.getD [],
  rg9_v.getD [],
  rg10_v.getD [],
  rg11_v.getD [],
  rg12_v.getD [],
  rg13_v.getD [],
  rg14_v.getD [],
  rg15_v.getD [],
  rg16_v.getD [],
  rg17_v.getD [],
  rg18_v.getD [],
  rg19_v.getD [],
  rg20_v.getD [],
  rg21_v.getD [],
  rg22_v.getD [],
  rg23_v.getD [],
  rg24_v.getD [],
  rg25_v.getD [],
  rg26_v.getD [],
  rg27_v.getD [],
  rg28_v.getD [],
  rg29_v.getD [],
  rg30_v.getD [],
  rg31_v.getD [],
  rg32_v.getD [],
  rg33_v.getD [],
  rg34_v.getD [],
  rg35_v.getD [],
  rg36_v.getD [],
  rg37_v.getD [],
  rg38_v.getD [],
  rg39_v.getD [],
  rg40_v.getD [],
  rg41_v.getD [],
  rg42_v.getD [],
  rg43_v.getD [],
  rg44_v.getD [],
  rg45_v.getD [],
  rg46_v.getD [],
  rg47_v.getD [],
  rg48_v.getD [],
  rg49_v.getD [],
  rg50_v.getD [],
  rg51_v.getD [],
  rg52_v.getD [],
  rg53_v.getD [],
  rg54_v.getD [],
  rg55_v.getD [],
  rg56_v.getD [],
  rg57_v.getD [],
  rg58_v.getD [],
  rg59_v.getD [],
  rg60_v.getD [],
  rg61_v.getD [],
  rg62_v.getD [],
  rg63_v.getD [],
  rg64_v.getD [],
  rg65_v.getD [],
  rg66_v.getD [],
  rg67_v.getD [],
  rg68_v.getD [],
  rg69_v.getD [],
  rg70_v.getD [],
  rg71_v.getD [],
  rg72_v.getD [],
  rg73_v.getD [],
  rg74_v.getD [],
  rg75_v.getD [],
  rg76_v.getD [],
  rg77_v.getD [],
  rg78_v.getD [],
  rg79_v.getD [],
  rg80_v.getD [],
  rg81_v.getD [],
  rg82_v.getD [],
  rg83_v.getD [],
  rg84_v.getD [],
  rg85_v.getD [],
  rg86_v.getD [],
  rg87_v.getD [],
  rg88_v.getD [],
  rg89_v.getD [],
  rg90_v.getD [],
  rg91_v.getD [],
  rg92_v.getD [],
  rg93_v.getD [],
  rg94_v.getD [],
  rg95_v.getD [],
  rg96_v.getD [],
  rg97_v.getD [],
  rg98_v.getD [],
  rg99_v.getD [],
  rg100_v.getD [],
  rg101_v.getD [],
  rg102_v.getD [],
  rg103_v.getD [],
  rg104_v.getD [],
  rg105_v.getD [],
  rg106_v.getD [],
  rg107_v.getD [],
  rg108_v.getD [],
  rg109_v.getD [],
  rg110_v.getD [],
  rg111_v.getD [],
  rg112_v.getD [],
  rg113_v.getD [],
  rg114_v.getD [],
  rg115_v.getD [],
  rg116_v.getD [],
  rg117_v.getD [],
  rg118_v.getD [],
  rg119_v.getD [],
  rg120_v.getD [],
  rg121_v.getD [],
  rg122_v.getD [],
  rg123_v.getD [],
  rg124_v.getD [],
  rg125_v.getD [],
  rg126_v.getD [],
  rg127_v.getD [],
  rg128_v.getD [],
  rg129_v.getD [],
  rg130_v.getD [],
  rg131_v.getD [],
  rg132_v.getD [],
  rg133_v.getD [],
  rg134_v.getD [],
  rg135_v.getD [],
  rg136_v.getD [],
  rg137_v.getD [],
  rg138_v.getD [],
  rg139_v.getD [],
  rg140_v.getD [],
  rg141_v.getD [],
  rg142_v.getD [],
  rg143_v.getD [],
  rg144_v.getD [],
  rg145_v.getD [],
  rg146_v.getD [],
  rg147_v.getD [],
  rg148_v.getD [],
  rg149_v.getD [],
  rg150_v.getD [],
  rg151_v.getD [],
  rg152_v.getD [],
  rg153_v.getD [],
  rg154_v.getD [],
  rg155_v.getD [],
  rg156_v.getD [],
  rg157_v.getD [],
  rg158_v.getD [],
  rg159_v.getD [],
  rg160_v.getD [],
  rg161_v.getD [],
  rg162_v.getD [],
  rg163_v.getD [],
  rg164_v.getD [],
  rg165_v.getD [],
  rg166_v.getD [],
  rg167_v.getD [],
  rg168_v.getD [],
  rg169_v.getD [],
  rg170_v.getD [],
  rg171_v.getD [],
  rg172_v.getD [],
  rg173_v.getD [],
  rg174_v.getD [],
  rg175_v.getD [],
  rg176_v.getD [],
  rg177_v.getD [],
  rg178_v.getD [],
  rg179_v.getD [],
  rg180_v.getD [],
  rg181_v.getD [],
  rg182_v.getD [],
  rg183_v.getD [],
  rg184_v.getD [],
  rg185_v.getD [],
  rg186_v.getD [],
  rg187_v.getD [],
  rg188_v.getD [],
  rg189_v.getD [],
  rg190_v.getD [],
  rg191_v.getD [],
  rg192_v.getD [],
  rg193_v.getD [],
  rg194_v.getD [],
  rg195_v.getD [],
  (rg196_0_v.getD [] ++ rg196_1_v.getD []),
  (rg197_0_v.getD [] ++ rg197_1_v.getD []),
  (rg198_0_v.getD [] ++ rg198_1_v.getD []),
  (rg199_0_v.getD [] ++ rg199_1_v.getD []),
  (rg200_0_v.getD [] ++ rg200_1_v.getD []),
  (rg201_0_v.getD [] ++ rg201_1_v.getD []),
  (rg202_0_v.getD [] ++ rg202_1_v.getD []),
  (rg203_0_v.getD [] ++ rg203_1_v.getD []),
  (rg204_0_v.getD [] ++ rg204_1_v.getD []),
  (rg205_0_v.getD [] ++ rg205_1_v.getD []),
  (rg206_0_v.getD [] ++ rg206_1_v.getD []),
  (rg207_0_v.getD [] ++ rg207_1_v.getD []),
  (rg208_0_v.getD [] ++ rg208_1_v.getD []),
  (rg209_0_v.getD [] ++ rg209_1_v.getD []),
  (rg210_0_v.getD [] ++ rg210_1_v.getD []),
  (rg211_0_v.getD [] ++ rg211_1_v.getD []),
  (rg212_0_v.getD [] ++ rg212_1_v.getD []),
  (rg213_0_v.getD [] ++ rg213_1_v.getD []),
  (rg214_0_v.getD [] ++ rg214_1_v.getD []),
  (rg215_0_v.getD [] ++ rg215_1_v.getD []),
  (rg216_0_v.getD [] ++ rg216_1_v.getD []),
  (rg217_0_v.getD [] ++ rg217_1_v.getD []),
  (rg218_0_v.getD [] ++ rg218_1_v.getD []),
  (rg219_0_v.getD [] ++ rg219_1_v.getD []),
  (rg220_0_v.getD [] ++ rg220_1_v.getD []),
  (rg221_0_v.getD [] ++ rg221_1_v.getD []),
  (rg222_0_v.getD [] ++ rg222_1_v.getD []),
  (rg223_0_v.getD [] ++ rg223_1_v.getD [] ++ rg223_2_v.getD [] ++ rg223_3_v.getD []),
  (rg224_0_v.getD [] ++ rg224_1_v.getD [] ++ rg224_2_v.getD [] ++ rg224_3_v.getD []),
  (rg225_0_v.getD [] ++ rg225_1_v.getD [] ++ rg225_2_v.getD [] ++ rg225_3_v.getD []),
  (rg226_0_v.getD [] ++ rg226_1_v.getD [] ++ rg226_2_v.getD [] ++ rg226_3_v.getD []),
  (rg227_0_v.getD [] ++ rg227_1_v.getD [] ++ rg227_2_v.getD [] ++ rg227_3_v.getD []),
  (rg228_0_v.getD [] ++ rg228_1_v.getD [] ++ rg228_2_v.getD [] ++ rg228_3_v.getD []),
  (rg229_0_v.getD [] ++ rg229_1_v.getD [] ++ rg229_2_v.getD [] ++ rg229_3_v.getD []),
  (rg230_0_v.getD [] ++ rg230_1_v.getD [] ++ rg230_2_v.getD [] ++ rg230_3_v.getD []),
  (rg231_0_v.getD [] ++ rg231_1_v.getD [] ++ rg231_2_v.getD [] ++ rg231_3_v.getD []),
  (rg232_0_v.getD [] ++ rg232_1_v.getD [] ++ rg232_2_v.getD [] ++ rg232_3_v.getD []),
  (rg233_0_v.getD [] ++ rg233_1_v.getD [] ++ rg233_2_v.getD [] ++ rg233_3_v.getD [])
]

abbrev gR (qi : Nat) (o : R0) := (o.getD []).getD qi []
abbrev gR2 (qi : Nat) (a b : R0) := (a.getD [] ++ b.getD []).getD qi []
abbrev gR4 (qi : Nat) (a b c d : R0) := (a.getD [] ++ b.getD [] ++ c.getD [] ++ d.getD []).getD qi []
noncomputable def rowsForMod (qi : Nat) : List (List Nat) := [
  gR qi rg0_v,
  gR qi rg1_v,
  gR qi rg2_v,
  gR qi rg3_v,
  gR qi rg4_v,
  gR qi rg5_v,
  gR qi rg6_v,
  gR qi rg7_v,
  gR qi rg8_v,
  gR qi rg9_v,
  gR qi rg10_v,
  gR qi rg11_v,
  gR qi rg12_v,
  gR qi rg13_v,
  gR qi rg14_v,
  gR qi rg15_v,
  gR qi rg16_v,
  gR qi rg17_v,
  gR qi rg18_v,
  gR qi rg19_v,
  gR qi rg20_v,
  gR qi rg21_v,
  gR qi rg22_v,
  gR qi rg23_v,
  gR qi rg24_v,
  gR qi rg25_v,
  gR qi rg26_v,
  gR qi rg27_v,
  gR qi rg28_v,
  gR qi rg29_v,
  gR qi rg30_v,
  gR qi rg31_v,
  gR qi rg32_v,
  gR qi rg33_v,
  gR qi rg34_v,
  gR qi rg35_v,
  gR qi rg36_v,
  gR qi rg37_v,
  gR qi rg38_v,
  gR qi rg39_v,
  gR qi rg40_v,
  gR qi rg41_v,
  gR qi rg42_v,
  gR qi rg43_v,
  gR qi rg44_v,
  gR qi rg45_v,
  gR qi rg46_v,
  gR qi rg47_v,
  gR qi rg48_v,
  gR qi rg49_v,
  gR qi rg50_v,
  gR qi rg51_v,
  gR qi rg52_v,
  gR qi rg53_v,
  gR qi rg54_v,
  gR qi rg55_v,
  gR qi rg56_v,
  gR qi rg57_v,
  gR qi rg58_v,
  gR qi rg59_v,
  gR qi rg60_v,
  gR qi rg61_v,
  gR qi rg62_v,
  gR qi rg63_v,
  gR qi rg64_v,
  gR qi rg65_v,
  gR qi rg66_v,
  gR qi rg67_v,
  gR qi rg68_v,
  gR qi rg69_v,
  gR qi rg70_v,
  gR qi rg71_v,
  gR qi rg72_v,
  gR qi rg73_v,
  gR qi rg74_v,
  gR qi rg75_v,
  gR qi rg76_v,
  gR qi rg77_v,
  gR qi rg78_v,
  gR qi rg79_v,
  gR qi rg80_v,
  gR qi rg81_v,
  gR qi rg82_v,
  gR qi rg83_v,
  gR qi rg84_v,
  gR qi rg85_v,
  gR qi rg86_v,
  gR qi rg87_v,
  gR qi rg88_v,
  gR qi rg89_v,
  gR qi rg90_v,
  gR qi rg91_v,
  gR qi rg92_v,
  gR qi rg93_v,
  gR qi rg94_v,
  gR qi rg95_v,
  gR qi rg96_v,
  gR qi rg97_v,
  gR qi rg98_v,
  gR qi rg99_v,
  gR qi rg100_v,
  gR qi rg101_v,
  gR qi rg102_v,
  gR qi rg103_v,
  gR qi rg104_v,
  gR qi rg105_v,
  gR qi rg106_v,
  gR qi rg107_v,
  gR qi rg108_v,
  gR qi rg109_v,
  gR qi rg110_v,
  gR qi rg111_v,
  gR qi rg112_v,
  gR qi rg113_v,
  gR qi rg114_v,
  gR qi rg115_v,
  gR qi rg116_v,
  gR qi rg117_v,
  gR qi rg118_v,
  gR qi rg119_v,
  gR qi rg120_v,
  gR qi rg121_v,
  gR qi rg122_v,
  gR qi rg123_v,
  gR qi rg124_v,
  gR qi rg125_v,
  gR qi rg126_v,
  gR qi rg127_v,
  gR qi rg128_v,
  gR qi rg129_v,
  gR qi rg130_v,
  gR qi rg131_v,
  gR qi rg132_v,
  gR qi rg133_v,
  gR qi rg134_v,
  gR qi rg135_v,
  gR qi rg136_v,
  gR qi rg137_v,
  gR qi rg138_v,
  gR qi rg139_v,
  gR qi rg140_v,
  gR qi rg141_v,
  gR qi rg142_v,
  gR qi rg143_v,
  gR qi rg144_v,
  gR qi rg145_v,
  gR qi rg146_v,
  gR qi rg147_v,
  gR qi rg148_v,
  gR qi rg149_v,
  gR qi rg150_v,
  gR qi rg151_v,
  gR qi rg152_v,
  gR qi rg153_v,
  gR qi rg154_v,
  gR qi rg155_v,
  gR qi rg156_v,
  gR qi rg157_v,
  gR qi rg158_v,
  gR qi rg159_v,
  gR qi rg160_v,
  gR qi rg161_v,
  gR qi rg162_v,
  gR qi rg163_v,
  gR qi rg164_v,
  gR qi rg165_v,
  gR qi rg166_v,
  gR qi rg167_v,
  gR qi rg168_v,
  gR qi rg169_v,
  gR qi rg170_v,
  gR qi rg171_v,
  gR qi rg172_v,
  gR qi rg173_v,
  gR qi rg174_v,
  gR qi rg175_v,
  gR qi rg176_v,
  gR qi rg177_v,
  gR qi rg178_v,
  gR qi rg179_v,
  gR qi rg180_v,
  gR qi rg181_v,
  gR qi rg182_v,
  gR qi rg183_v,
  gR qi rg184_v,
  gR qi rg185_v,
  gR qi rg186_v,
  gR qi rg187_v,
  gR qi rg188_v,
  gR qi rg189_v,
  gR qi rg190_v,
  gR qi rg191_v,
  gR qi rg192_v,
  gR qi rg193_v,
  gR qi rg194_v,
  gR qi rg195_v,
  gR2 qi rg196_0_v rg196_1_v,
  gR2 qi rg197_0_v rg197_1_v,
  gR2 qi rg198_0_v rg198_1_v,
  gR2 qi rg199_0_v rg199_1_v,
  gR2 qi rg200_0_v rg200_1_v,
  gR2 qi rg201_0_v rg201_1_v,
  gR2 qi rg202_0_v rg202_1_v,
  gR2 qi rg203_0_v rg203_1_v,
  gR2 qi rg204_0_v rg204_1_v,
  gR2 qi rg205_0_v rg205_1_v,
  gR2 qi rg206_0_v rg206_1_v,
  gR2 qi rg207_0_v rg207_1_v,
  gR2 qi rg208_0_v rg208_1_v,
  gR2 qi rg209_0_v rg209_1_v,
  gR2 qi rg210_0_v rg210_1_v,
  gR2 qi rg211_0_v rg211_1_v,
  gR2 qi rg212_0_v rg212_1_v,
  gR2 qi rg213_0_v rg213_1_v,
  gR2 qi rg214_0_v rg214_1_v,
  gR2 qi rg215_0_v rg215_1_v,
  gR2 qi rg216_0_v rg216_1_v,
  gR2 qi rg217_0_v rg217_1_v,
  gR2 qi rg218_0_v rg218_1_v,
  gR2 qi rg219_0_v rg219_1_v,
  gR2 qi rg220_0_v rg220_1_v,
  gR2 qi rg221_0_v rg221_1_v,
  gR2 qi rg222_0_v rg222_1_v,
  gR4 qi rg223_0_v rg223_1_v rg223_2_v rg223_3_v,
  gR4 qi rg224_0_v rg224_1_v rg224_2_v rg224_3_v,
  gR4 qi rg225_0_v rg225_1_v rg225_2_v rg225_3_v,
  gR4 qi rg226_0_v rg226_1_v rg226_2_v rg226_3_v,
  gR4 qi rg227_0_v rg227_1_v rg227_2_v rg227_3_v,
  gR4 qi rg228_0_v rg228_1_v rg228_2_v rg228_3_v,
  gR4 qi rg229_0_v rg229_1_v rg229_2_v rg229_3_v,
  gR4 qi rg230_0_v rg230_1_v rg230_2_v rg230_3_v,
  gR4 qi rg231_0_v rg231_1_v rg231_2_v rg231_3_v,
  gR4 qi rg232_0_v rg232_1_v rg232_2_v rg232_3_v,
  gR4 qi rg233_0_v rg233_1_v rg233_2_v rg233_3_v
]

end
end F260Rows
end F260

namespace F260
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream F260Rows WheelCert Comp CompSlice Fine35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kLogD_v : Option (List (Nat × Int × Nat × Nat)) := by guard_target = (fun _ : ?v = buildLogD => Option (List (Nat × Int × Nat × Nat))) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kLogD_eq : PLift (kLogD_v = buildLogD) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
noncomputable def kLogDSome : PLift (kLogD_v.isSome = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs32_v : Option (List KnotChunk) := by guard_target = (fun _ : ?v = buildKnotChunks 32 => Option (List KnotChunk)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs32_eq : PLift (kcs32_v = buildKnotChunks 32) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs16_v : Option (List KnotChunk) := by guard_target = (fun _ : ?v = buildKnotChunks 16 => Option (List KnotChunk)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs16_eq : PLift (kcs16_v = buildKnotChunks 16) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs8_v : Option (List KnotChunk) := by guard_target = (fun _ : ?v = buildKnotChunks 8 => Option (List KnotChunk)) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs8_eq : PLift (kcs8_v = buildKnotChunks 8) := ⟨by decide +kernel⟩


theorem hLogD_eq : buildLogD = some (kLogD_v.getD []) := by
  have hs := kLogDSome.down
  cases hv : kLogD_v with
  | none => simp [hv] at hs
  | some xs => simpa [hv] using kLogD_eq.down.symm

set_option maxHeartbeats 0 in
noncomputable def kU12 : PLift (checkU12F (rowsForMod 11) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU4 : PLift (checkUShF (rowsForMod 11) 4 35 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU3 : PLift (checkUShF (rowsForMod 11) 3 24 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU2 : PLift (checkUShF (rowsForMod 11) 2 23 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU1 : PLift (checkUShF (rowsForMod 11) 1 22 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU0 : PLift (checkUShF (rowsForMod 11) 0 21 7 = true) := ⟨by decide +kernel⟩

theorem bool_cons_ok {b : Bool} {bs : List Bool}
    (h : (b :: bs).all id = true) : b = true ∧ bs.all id = true := by
  simp only [List.all_cons, id_eq, Bool.and_eq_true] at h; exact h

theorem all_get_ok {bs : List Bool} (h : bs.all id = true) (i : Nat) (hi : i < bs.length) :
    bs[i] = true := by
  have := List.all_eq_true.mp h bs[i] (List.getElem_mem hi); simpa using this


noncomputable def checkClassRangeOpt (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (kcsOpt : Option (List KnotChunk)) (logDs : List (Nat × Int × Nat × Nat))
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (lo cnt : Nat) : Bool :=
  match kcsOpt with
  | none => false
  | some kcs => checkClassRange sp w2 w3 w4 w5 w6 w7 kcs logDs l1 l2 l3 l4 l5 l6 l7 lo cnt

theorem checkClassRangeAuto_of_opt {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : Nat}
    {kcsOpt : Option (List KnotChunk)} {logDs : List (Nat × Int × Nat × Nat)}
    {l1 l2 l3 l4 l5 l6 l7 : List LevelSum} {lo cnt : Nat}
    (hk : kcsOpt = buildKnotChunks sp.st0)
    (h : checkClassRangeOpt sp w2 w3 w4 w5 w6 w7 kcsOpt logDs l1 l2 l3 l4 l5 l6 l7 lo cnt = true) :
    checkClassRangeAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo cnt = true := by
  unfold checkClassRangeAuto
  rw [← hk]
  exact h

noncomputable def checkClassPairOpt (sp : ModSpec) (w2 w3 w4 w5 w6 w7 : Nat)
    (kcsOpt : Option (List KnotChunk)) (logDs : List (Nat × Int × Nat × Nat))
    (l1 l2 l3 l4 l5 l6 l7 : List LevelSum) (lo0 cnt0 lo1 cnt1 : Nat) : Bool :=
  match kcsOpt with
  | none => false
  | some kcs =>
    let cm := mkModMasks sp w2 w3 w4 w5 w6 w7
    let preps := kcs.map (mkChunkPrep sp logDs)
    let h1Totals := mkH1Totals sp l1
    checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 &&
    checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo1 cnt1

theorem checkClassPairAuto_of_opt {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : Nat}
    {kcsOpt : Option (List KnotChunk)} {logDs : List (Nat × Int × Nat × Nat)}
    {l1 l2 l3 l4 l5 l6 l7 : List LevelSum} {lo0 cnt0 lo1 cnt1 : Nat}
    (hk : kcsOpt = buildKnotChunks sp.st0)
    (h : checkClassPairOpt sp w2 w3 w4 w5 w6 w7 kcsOpt logDs l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 lo1 cnt1 = true) :
    checkClassPairAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 lo1 cnt1 = true := by
  unfold checkClassPairAuto
  rw [← hk]
  exact h

abbrev FCOpt := Option (Nat × Nat × Nat × List Nat)
noncomputable def fCS (d c r : Nat) (p : FCOpt) : FCOpt := match p with | some (a, x, y, _) => extractFineChunkF d c r a x y | none => none
noncomputable def fCR (p : FCOpt) : List Nat := match p with | some (_, _, _, rs) => rs | none => []
noncomputable def fC0 (d c : Nat) : FCOpt := extractFineChunkF d c 0 (rowAnc 0).1 (rowAnc 0).2.1 (rowAnc 0).2.2

noncomputable def encLS (x : LevelSum) : Nat × Nat × Nat × Nat × Nat × List Nat :=
  (x.cbL, x.w0L, x.cbU, x.w0U, x.prevK0, x.chunks)
noncomputable def decLS (t : Nat × Nat × Nat × Nat × Nat × List Nat) : LevelSum :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
theorem decLS_encLS (x : LevelSum) : decLS (encLS x) = x := by cases x; rfl
noncomputable def checkFinePreOne (d : Nat) (kcs : List KnotChunk) (logDs : List (Nat × Int × Nat × Nat))
    (f2 f3 f4 : List (Nat × Nat × Nat × Nat × Nat × List Nat)) (c1567 : List (List (List Nat))) (c : Nat) : Bool :=
  let st0 := (fineSpec d).st0
  let sh := coarseSh d
  match lookupTail st0 sh 16 1 c1567, lookupTail st0 sh 16 5 c1567,
        lookupTail st0 sh 16 6 c1567, lookupTail st0 sh 16 7 c1567 with
  | some l1, some l5, some l6, some l7 =>
    checkClassRangeFine d 16 16 16 kcs logDs l1 (f2.map decLS) (f3.map decLS) (f4.map decLS) l5 l6 l7 c 1
  | _, _, _, _ => false

noncomputable def checkFinePreOneAuto (d : Nat) (logDs : List (Nat × Int × Nat × Nat))
    (f2 f3 f4 : List (Nat × Nat × Nat × Nat × Nat × List Nat)) (c1567 : List (List (List Nat))) (c : Nat) : Bool :=
  let st0 := (fineSpec d).st0
  let sh := coarseSh d
  match lookupTail st0 sh 16 1 c1567, lookupTail st0 sh 16 5 c1567,
        lookupTail st0 sh 16 6 c1567, lookupTail st0 sh 16 7 c1567 with
  | some l1, some l5, some l6, some l7 =>
    checkClassRangeFineAuto d 16 16 16 logDs l1 (f2.map decLS) (f3.map decLS) (f4.map decLS) l5 l6 l7 c 1
  | _, _, _, _ => false


end
end Certs
end F260
