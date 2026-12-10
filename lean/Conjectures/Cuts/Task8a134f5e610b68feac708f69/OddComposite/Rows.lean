import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Rows1
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Rows2

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Rows at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section

namespace EvenEightA524
namespace EvenEightA524Rows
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
  (decRowOpt 2 0 rg196_v).getD [],
  (decRowOpt 2 0 rg197_v).getD [],
  (decRowOpt 2 0 rg198_v).getD [],
  (decRowOpt 2 0 rg199_v).getD [],
  (decRowOpt 2 0 rg200_v).getD [],
  (decRowOpt 2 0 rg201_v).getD [],
  (decRowOpt 2 0 rg202_v).getD [],
  (decRowOpt 2 0 rg203_v).getD [],
  (decRowOpt 2 0 rg204_v).getD [],
  (decRowOpt 2 0 rg205_v).getD [],
  (decRowOpt 2 0 rg206_v).getD [],
  (decRowOpt 2 0 rg207_v).getD [],
  (decRowOpt 2 0 rg208_v).getD [],
  (decRowOpt 2 0 rg209_v).getD [],
  (decRowOpt 2 0 rg210_v).getD [],
  (decRowOpt 2 0 rg211_v).getD [],
  (decRowOpt 2 0 rg212_v).getD [],
  (decRowOpt 2 0 rg213_v).getD [],
  (decRowOpt 2 0 rg214_v).getD [],
  (decRowOpt 2 0 rg215_v).getD [],
  (decRowOpt 2 0 rg216_v).getD [],
  (decRowOpt 2 0 rg217_v).getD [],
  (decRowOpt 2 0 rg218_v).getD [],
  ((decRowOpt 4 0 rg219_0_v).getD [] ++ (decRowOpt 4 0 rg219_1_v).getD []),
  ((decRowOpt 4 0 rg220_0_v).getD [] ++ (decRowOpt 4 0 rg220_1_v).getD []),
  ((decRowOpt 4 0 rg221_0_v).getD [] ++ (decRowOpt 4 0 rg221_1_v).getD []),
  ((decRowOpt 4 0 rg222_0_v).getD [] ++ (decRowOpt 4 0 rg222_1_v).getD []),
  ((decRowOpt 4 0 rg223_0_v).getD [] ++ (decRowOpt 4 0 rg223_1_v).getD []),
  ((decRowOpt 4 0 rg224_0_v).getD [] ++ (decRowOpt 4 0 rg224_1_v).getD []),
  ((decRowOpt 4 0 rg225_0_v).getD [] ++ (decRowOpt 4 0 rg225_1_v).getD []),
  ((decRowOpt 4 0 rg226_0_v).getD [] ++ (decRowOpt 4 0 rg226_1_v).getD []),
  ((decRowOpt 4 0 rg227_0_v).getD [] ++ (decRowOpt 4 0 rg227_1_v).getD []),
  ((decRowOpt 4 0 rg228_0_v).getD [] ++ (decRowOpt 4 0 rg228_1_v).getD []),
  ((decRowOpt 4 0 rg229_0_v).getD [] ++ (decRowOpt 4 0 rg229_1_v).getD []),
  ((decRowOpt 4 0 rg230_0_v).getD [] ++ (decRowOpt 4 0 rg230_1_v).getD []),
  ((decRowOpt 4 0 rg231_0_v).getD [] ++ (decRowOpt 4 0 rg231_1_v).getD []),
  ((decRowOpt 4 0 rg232_0_v).getD [] ++ (decRowOpt 4 0 rg232_1_v).getD []),
  ((decRowOpt 4 0 rg233_0_v).getD [] ++ (decRowOpt 4 0 rg233_1_v).getD [])
]

noncomputable def rowsForMod (qi : Nat) : List (List Nat) := [
  (rg0_v.getD []).getD qi [],
  (rg1_v.getD []).getD qi [],
  (rg2_v.getD []).getD qi [],
  (rg3_v.getD []).getD qi [],
  (rg4_v.getD []).getD qi [],
  (rg5_v.getD []).getD qi [],
  (rg6_v.getD []).getD qi [],
  (rg7_v.getD []).getD qi [],
  (rg8_v.getD []).getD qi [],
  (rg9_v.getD []).getD qi [],
  (rg10_v.getD []).getD qi [],
  (rg11_v.getD []).getD qi [],
  (rg12_v.getD []).getD qi [],
  (rg13_v.getD []).getD qi [],
  (rg14_v.getD []).getD qi [],
  (rg15_v.getD []).getD qi [],
  (rg16_v.getD []).getD qi [],
  (rg17_v.getD []).getD qi [],
  (rg18_v.getD []).getD qi [],
  (rg19_v.getD []).getD qi [],
  (rg20_v.getD []).getD qi [],
  (rg21_v.getD []).getD qi [],
  (rg22_v.getD []).getD qi [],
  (rg23_v.getD []).getD qi [],
  (rg24_v.getD []).getD qi [],
  (rg25_v.getD []).getD qi [],
  (rg26_v.getD []).getD qi [],
  (rg27_v.getD []).getD qi [],
  (rg28_v.getD []).getD qi [],
  (rg29_v.getD []).getD qi [],
  (rg30_v.getD []).getD qi [],
  (rg31_v.getD []).getD qi [],
  (rg32_v.getD []).getD qi [],
  (rg33_v.getD []).getD qi [],
  (rg34_v.getD []).getD qi [],
  (rg35_v.getD []).getD qi [],
  (rg36_v.getD []).getD qi [],
  (rg37_v.getD []).getD qi [],
  (rg38_v.getD []).getD qi [],
  (rg39_v.getD []).getD qi [],
  (rg40_v.getD []).getD qi [],
  (rg41_v.getD []).getD qi [],
  (rg42_v.getD []).getD qi [],
  (rg43_v.getD []).getD qi [],
  (rg44_v.getD []).getD qi [],
  (rg45_v.getD []).getD qi [],
  (rg46_v.getD []).getD qi [],
  (rg47_v.getD []).getD qi [],
  (rg48_v.getD []).getD qi [],
  (rg49_v.getD []).getD qi [],
  (rg50_v.getD []).getD qi [],
  (rg51_v.getD []).getD qi [],
  (rg52_v.getD []).getD qi [],
  (rg53_v.getD []).getD qi [],
  (rg54_v.getD []).getD qi [],
  (rg55_v.getD []).getD qi [],
  (rg56_v.getD []).getD qi [],
  (rg57_v.getD []).getD qi [],
  (rg58_v.getD []).getD qi [],
  (rg59_v.getD []).getD qi [],
  (rg60_v.getD []).getD qi [],
  (rg61_v.getD []).getD qi [],
  (rg62_v.getD []).getD qi [],
  (rg63_v.getD []).getD qi [],
  (rg64_v.getD []).getD qi [],
  (rg65_v.getD []).getD qi [],
  (rg66_v.getD []).getD qi [],
  (rg67_v.getD []).getD qi [],
  (rg68_v.getD []).getD qi [],
  (rg69_v.getD []).getD qi [],
  (rg70_v.getD []).getD qi [],
  (rg71_v.getD []).getD qi [],
  (rg72_v.getD []).getD qi [],
  (rg73_v.getD []).getD qi [],
  (rg74_v.getD []).getD qi [],
  (rg75_v.getD []).getD qi [],
  (rg76_v.getD []).getD qi [],
  (rg77_v.getD []).getD qi [],
  (rg78_v.getD []).getD qi [],
  (rg79_v.getD []).getD qi [],
  (rg80_v.getD []).getD qi [],
  (rg81_v.getD []).getD qi [],
  (rg82_v.getD []).getD qi [],
  (rg83_v.getD []).getD qi [],
  (rg84_v.getD []).getD qi [],
  (rg85_v.getD []).getD qi [],
  (rg86_v.getD []).getD qi [],
  (rg87_v.getD []).getD qi [],
  (rg88_v.getD []).getD qi [],
  (rg89_v.getD []).getD qi [],
  (rg90_v.getD []).getD qi [],
  (rg91_v.getD []).getD qi [],
  (rg92_v.getD []).getD qi [],
  (rg93_v.getD []).getD qi [],
  (rg94_v.getD []).getD qi [],
  (rg95_v.getD []).getD qi [],
  (rg96_v.getD []).getD qi [],
  (rg97_v.getD []).getD qi [],
  (rg98_v.getD []).getD qi [],
  (rg99_v.getD []).getD qi [],
  (rg100_v.getD []).getD qi [],
  (rg101_v.getD []).getD qi [],
  (rg102_v.getD []).getD qi [],
  (rg103_v.getD []).getD qi [],
  (rg104_v.getD []).getD qi [],
  (rg105_v.getD []).getD qi [],
  (rg106_v.getD []).getD qi [],
  (rg107_v.getD []).getD qi [],
  (rg108_v.getD []).getD qi [],
  (rg109_v.getD []).getD qi [],
  (rg110_v.getD []).getD qi [],
  (rg111_v.getD []).getD qi [],
  (rg112_v.getD []).getD qi [],
  (rg113_v.getD []).getD qi [],
  (rg114_v.getD []).getD qi [],
  (rg115_v.getD []).getD qi [],
  (rg116_v.getD []).getD qi [],
  (rg117_v.getD []).getD qi [],
  (rg118_v.getD []).getD qi [],
  (rg119_v.getD []).getD qi [],
  (rg120_v.getD []).getD qi [],
  (rg121_v.getD []).getD qi [],
  (rg122_v.getD []).getD qi [],
  (rg123_v.getD []).getD qi [],
  (rg124_v.getD []).getD qi [],
  (rg125_v.getD []).getD qi [],
  (rg126_v.getD []).getD qi [],
  (rg127_v.getD []).getD qi [],
  (rg128_v.getD []).getD qi [],
  (rg129_v.getD []).getD qi [],
  (rg130_v.getD []).getD qi [],
  (rg131_v.getD []).getD qi [],
  (rg132_v.getD []).getD qi [],
  (rg133_v.getD []).getD qi [],
  (rg134_v.getD []).getD qi [],
  (rg135_v.getD []).getD qi [],
  (rg136_v.getD []).getD qi [],
  (rg137_v.getD []).getD qi [],
  (rg138_v.getD []).getD qi [],
  (rg139_v.getD []).getD qi [],
  (rg140_v.getD []).getD qi [],
  (rg141_v.getD []).getD qi [],
  (rg142_v.getD []).getD qi [],
  (rg143_v.getD []).getD qi [],
  (rg144_v.getD []).getD qi [],
  (rg145_v.getD []).getD qi [],
  (rg146_v.getD []).getD qi [],
  (rg147_v.getD []).getD qi [],
  (rg148_v.getD []).getD qi [],
  (rg149_v.getD []).getD qi [],
  (rg150_v.getD []).getD qi [],
  (rg151_v.getD []).getD qi [],
  (rg152_v.getD []).getD qi [],
  (rg153_v.getD []).getD qi [],
  (rg154_v.getD []).getD qi [],
  (rg155_v.getD []).getD qi [],
  (rg156_v.getD []).getD qi [],
  (rg157_v.getD []).getD qi [],
  (rg158_v.getD []).getD qi [],
  (rg159_v.getD []).getD qi [],
  (rg160_v.getD []).getD qi [],
  (rg161_v.getD []).getD qi [],
  (rg162_v.getD []).getD qi [],
  (rg163_v.getD []).getD qi [],
  (rg164_v.getD []).getD qi [],
  (rg165_v.getD []).getD qi [],
  (rg166_v.getD []).getD qi [],
  (rg167_v.getD []).getD qi [],
  (rg168_v.getD []).getD qi [],
  (rg169_v.getD []).getD qi [],
  (rg170_v.getD []).getD qi [],
  (rg171_v.getD []).getD qi [],
  (rg172_v.getD []).getD qi [],
  (rg173_v.getD []).getD qi [],
  (rg174_v.getD []).getD qi [],
  (rg175_v.getD []).getD qi [],
  (rg176_v.getD []).getD qi [],
  (rg177_v.getD []).getD qi [],
  (rg178_v.getD []).getD qi [],
  (rg179_v.getD []).getD qi [],
  (rg180_v.getD []).getD qi [],
  (rg181_v.getD []).getD qi [],
  (rg182_v.getD []).getD qi [],
  (rg183_v.getD []).getD qi [],
  (rg184_v.getD []).getD qi [],
  (rg185_v.getD []).getD qi [],
  (rg186_v.getD []).getD qi [],
  (rg187_v.getD []).getD qi [],
  (rg188_v.getD []).getD qi [],
  (rg189_v.getD []).getD qi [],
  (rg190_v.getD []).getD qi [],
  (rg191_v.getD []).getD qi [],
  (rg192_v.getD []).getD qi [],
  (rg193_v.getD []).getD qi [],
  (rg194_v.getD []).getD qi [],
  (rg195_v.getD []).getD qi [],
  decRowOptAt 2 0 qi rg196_v,
  decRowOptAt 2 0 qi rg197_v,
  decRowOptAt 2 0 qi rg198_v,
  decRowOptAt 2 0 qi rg199_v,
  decRowOptAt 2 0 qi rg200_v,
  decRowOptAt 2 0 qi rg201_v,
  decRowOptAt 2 0 qi rg202_v,
  decRowOptAt 2 0 qi rg203_v,
  decRowOptAt 2 0 qi rg204_v,
  decRowOptAt 2 0 qi rg205_v,
  decRowOptAt 2 0 qi rg206_v,
  decRowOptAt 2 0 qi rg207_v,
  decRowOptAt 2 0 qi rg208_v,
  decRowOptAt 2 0 qi rg209_v,
  decRowOptAt 2 0 qi rg210_v,
  decRowOptAt 2 0 qi rg211_v,
  decRowOptAt 2 0 qi rg212_v,
  decRowOptAt 2 0 qi rg213_v,
  decRowOptAt 2 0 qi rg214_v,
  decRowOptAt 2 0 qi rg215_v,
  decRowOptAt 2 0 qi rg216_v,
  decRowOptAt 2 0 qi rg217_v,
  decRowOptAt 2 0 qi rg218_v,
  decRowOpt2At 4 0 qi rg219_0_v rg219_1_v,
  decRowOpt2At 4 0 qi rg220_0_v rg220_1_v,
  decRowOpt2At 4 0 qi rg221_0_v rg221_1_v,
  decRowOpt2At 4 0 qi rg222_0_v rg222_1_v,
  decRowOpt2At 4 0 qi rg223_0_v rg223_1_v,
  decRowOpt2At 4 0 qi rg224_0_v rg224_1_v,
  decRowOpt2At 4 0 qi rg225_0_v rg225_1_v,
  decRowOpt2At 4 0 qi rg226_0_v rg226_1_v,
  decRowOpt2At 4 0 qi rg227_0_v rg227_1_v,
  decRowOpt2At 4 0 qi rg228_0_v rg228_1_v,
  decRowOpt2At 4 0 qi rg229_0_v rg229_1_v,
  decRowOpt2At 4 0 qi rg230_0_v rg230_1_v,
  decRowOpt2At 4 0 qi rg231_0_v rg231_1_v,
  decRowOpt2At 4 0 qi rg232_0_v rg232_1_v,
  decRowOpt2At 4 0 qi rg233_0_v rg233_1_v
]

end
end EvenEightA524Rows
end EvenEightA524


namespace EvenEightA524
namespace Certs
noncomputable section
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream EvenEightA524Rows WheelCert Comp CompSlice

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kLogD_v : Option (List (Nat × Int × Nat × Nat)) := by
  guard_target = (fun _ : ?v = buildLogD => Option (List (Nat × Int × Nat × Nat))) (by reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kLogD_eq : PLift (kLogD_v = buildLogD) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
noncomputable def kLogDSome : PLift (kLogD_v.isSome = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs32_v : Option (List KnotChunk) := by
  guard_target = (fun _ : ?v = buildKnotChunks 32 => Option (List KnotChunk)) (by reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs32_eq : PLift (kcs32_v = buildKnotChunks 32) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs16_v : Option (List KnotChunk) := by
  guard_target = (fun _ : ?v = buildKnotChunks 16 => Option (List KnotChunk)) (by reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs16_eq : PLift (kcs16_v = buildKnotChunks 16) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs8_v : Option (List KnotChunk) := by
  guard_target = (fun _ : ?v = buildKnotChunks 8 => Option (List KnotChunk)) (by reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def kcs8_eq : PLift (kcs8_v = buildKnotChunks 8) := ⟨by decide +kernel⟩


theorem hLogD_eq : buildLogD = some (kLogD_v.getD []) := by
  have hs := kLogDSome.down
  cases hv : kLogD_v with
  | none => simp [hv] at hs
  | some xs => simpa [hv] using kLogD_eq.down.symm

set_option maxHeartbeats 0 in
noncomputable def kU12 : PLift (checkU12F (rowsForMod 10) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU3 : PLift (checkUShF (rowsForMod 10) 3 35 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU2 : PLift (checkUShF (rowsForMod 10) 2 23 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU1 : PLift (checkUShF (rowsForMod 10) 1 22 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def kU0 : PLift (checkUShF (rowsForMod 10) 0 21 4 = true) := ⟨by decide +kernel⟩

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

end
end Certs
end EvenEightA524
