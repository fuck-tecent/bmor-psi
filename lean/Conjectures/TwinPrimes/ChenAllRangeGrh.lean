import Conjectures.TwinPrimes.ChenAllRangeReduction
import Conjectures.TwinPrimes.ChenAllRangeGrh.EngineG
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf01
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf02
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf03
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf04
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf05
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf06
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf07
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf08
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf09
import Conjectures.TwinPrimes.ChenAllRangeGrh.Leaf10

namespace MidRegime0
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem snaps_valid (H : ChenMidRange.GRH) : RegimeSnapValid cfg :=
  regime_streams_sound H cfg headTblT headTblF headMaxTT headMaxTF headTbl_ok hdr_ok gap_ok m0_ok m1_ok
theorem win_valid : winTbl.AllValid := (WinTree.node_valid (WinTree.node_valid (WinTree.checkAll_sound winB0 winB0_ok) (WinTree.checkAll_sound winB1 winB1_ok)) (WinTree.node_valid (WinTree.checkAll_sound winB2 winB2_ok) (WinTree.checkAll_sound winB3 winB3_ok)))
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (759 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (790 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (762 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s0 759 762 cellsB0_s0_ok x hx hlo hs0
  have hlo : (762 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (766 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s1 762 766 cellsB0_s1_ok x hx hlo hs1
  have hlo : (766 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (772 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s2 766 772 cellsB0_s2_ok x hx hlo hs2
  have hlo : (772 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (778 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s3 772 778 cellsB0_s3_ok x hx hlo hs3
  have hlo : (778 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (784 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s4 778 784 cellsB0_s4_ok x hx hlo hs4
  have hlo : (784 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB0_s5 784 790 cellsB0_s5_ok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (790 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (826 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (796 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s0 790 796 cellsB1_s0_ok x hx hlo hs0
  have hlo : (796 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (802 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s1 796 802 cellsB1_s1_ok x hx hlo hs1
  have hlo : (802 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (808 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s2 802 808 cellsB1_s2_ok x hx hlo hs2
  have hlo : (808 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (814 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s3 808 814 cellsB1_s3_ok x hx hlo hs3
  have hlo : (814 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (820 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s4 814 820 cellsB1_s4_ok x hx hlo hs4
  have hlo : (820 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB1_s5 820 826 cellsB1_s5_ok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (826 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (862 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (832 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s0 826 832 cellsB2_s0_ok x hx hlo hs0
  have hlo : (832 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (838 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s1 832 838 cellsB2_s1_ok x hx hlo hs1
  have hlo : (838 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (844 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s2 838 844 cellsB2_s2_ok x hx hlo hs2
  have hlo : (844 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (850 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s3 844 850 cellsB2_s3_ok x hx hlo hs3
  have hlo : (850 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (856 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s4 850 856 cellsB2_s4_ok x hx hlo hs4
  have hlo : (856 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB2_s5 856 862 cellsB2_s5_ok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (862 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (930 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (871 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s0 862 871 cellsB3_s0_ok x hx hlo hs0
  have hlo : (871 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (880 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s1 871 880 cellsB3_s1_ok x hx hlo hs1
  have hlo : (880 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (890 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s2 880 890 cellsB3_s2_ok x hx hlo hs2
  have hlo : (890 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (902 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s3 890 902 cellsB3_s3_ok x hx hlo hs3
  have hlo : (902 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (915 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s4 902 915 cellsB3_s4_ok x hx hlo hs4
  have hlo : (915 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB3_s5 915 930 cellsB3_s5_ok x hx hlo hhi
private theorem batchB4_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (930 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1048 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (945 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s0 930 945 cellsB4_s0_ok x hx hlo hs0
  have hlo : (945 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (963 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s1 945 963 cellsB4_s1_ok x hx hlo hs1
  have hlo : (963 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (982 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s2 963 982 cellsB4_s2_ok x hx hlo hs2
  have hlo : (982 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1000 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s3 982 1000 cellsB4_s3_ok x hx hlo hs3
  have hlo : (1000 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1024 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s4 1000 1024 cellsB4_s4_ok x hx hlo hs4
  have hlo : (1024 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB4_s5 1024 1048 cellsB4_s5_ok x hx hlo hhi
private theorem batchB5_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1048 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1217 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1075 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s0 1048 1075 cellsB5_s0_ok x hx hlo hs0
  have hlo : (1075 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1099 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s1 1075 1099 cellsB5_s1_ok x hx hlo hs1
  have hlo : (1099 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1128 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s2 1099 1128 cellsB5_s2_ok x hx hlo hs2
  have hlo : (1128 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1155 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s3 1128 1155 cellsB5_s3_ok x hx hlo hs3
  have hlo : (1155 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1186 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s4 1155 1186 cellsB5_s4_ok x hx hlo hs4
  have hlo : (1186 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB5_s5 1186 1217 cellsB5_s5_ok x hx hlo hhi
private theorem batchB6_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1217 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1416 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1248 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB6_s0 1217 1248 cellsB6_s0_ok x hx hlo hs0
  have hlo : (1248 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1281 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB6_s1 1248 1281 cellsB6_s1_ok x hx hlo hs1
  have hlo : (1281 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1313 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB6_s2 1281 1313 cellsB6_s2_ok x hx hlo hs2
  have hlo : (1313 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1346 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB6_s3 1313 1346 cellsB6_s3_ok x hx hlo hs3
  have hlo : (1346 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1380 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB6_s4 1346 1380 cellsB6_s4_ok x hx hlo hs4
  have hlo : (1380 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB6_s5 1380 1416 cellsB6_s5_ok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (759 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1440 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (790 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (790 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (826 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (826 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (862 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (862 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (930 : ℝ) / 16
  · exact batchB3_counted H hreg hwin hx hlo h3
  have hlo : (930 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  by_cases h4 : Real.log (x : ℝ) ≤ (1048 : ℝ) / 16
  · exact batchB4_counted H hreg hwin hx hlo h4
  have hlo : (1048 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h4).le
  by_cases h5 : Real.log (x : ℝ) ≤ (1217 : ℝ) / 16
  · exact batchB5_counted H hreg hwin hx hlo h5
  have hlo : (1217 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h5).le
  by_cases h6 : Real.log (x : ℝ) ≤ (1416 : ℝ) / 16
  · exact batchB6_counted H hreg hwin hx hlo h6
  have hlo : (1416 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h6).le
  exact checkMidCellBatch_sound H hreg hwin cellsB7 1416 1440 cellsB7_ok x hx hlo hhi
end MidRegime0
namespace MidRegime1
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem snaps_valid (H : ChenMidRange.GRH) : RegimeSnapValid cfg :=
  regime_streams_sound H cfg headTblT headTblF headMaxTT headMaxTF headTbl_ok hdr_ok gap_ok m0_ok m1_ok
theorem win_valid : winTbl.AllValid := (WinTree.node_valid (WinTree.checkAll_sound winB0 winB0_ok) (WinTree.node_valid (WinTree.checkAll_sound winB1 winB1_ok) (WinTree.checkAll_sound winB2 winB2_ok)))
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1440 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1687 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1482 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s0 1440 1482 cellsB0_s0_ok x hx hlo hs0
  have hlo : (1482 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1526 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s1 1482 1526 cellsB0_s1_ok x hx hlo hs1
  have hlo : (1526 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1572 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s2 1526 1572 cellsB0_s2_ok x hx hlo hs2
  have hlo : (1572 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1620 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s3 1572 1620 cellsB0_s3_ok x hx hlo hs3
  have hlo : (1620 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1670 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s4 1620 1670 cellsB0_s4_ok x hx hlo hs4
  have hlo : (1670 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB0_s5 1670 1687 cellsB0_s5_ok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1687 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (1952 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (1738 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s0 1687 1738 cellsB1_s0_ok x hx hlo hs0
  have hlo : (1738 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (1784 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s1 1738 1784 cellsB1_s1_ok x hx hlo hs1
  have hlo : (1784 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (1832 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s2 1784 1832 cellsB1_s2_ok x hx hlo hs2
  have hlo : (1832 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (1882 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s3 1832 1882 cellsB1_s3_ok x hx hlo hs3
  have hlo : (1882 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (1934 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s4 1882 1934 cellsB1_s4_ok x hx hlo hs4
  have hlo : (1934 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB1_s5 1934 1952 cellsB1_s5_ok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1952 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (2260 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (2007 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s0 1952 2007 cellsB2_s0_ok x hx hlo hs0
  have hlo : (2007 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (2064 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s1 2007 2064 cellsB2_s1_ok x hx hlo hs1
  have hlo : (2064 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (2112 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s2 2064 2112 cellsB2_s2_ok x hx hlo hs2
  have hlo : (2112 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (2174 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s3 2112 2174 cellsB2_s3_ok x hx hlo hs3
  have hlo : (2174 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (2238 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s4 2174 2238 cellsB2_s4_ok x hx hlo hs4
  have hlo : (2238 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB2_s5 2238 2260 cellsB2_s5_ok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (2260 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (2639 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (2318 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s0 2260 2318 cellsB3_s0_ok x hx hlo hs0
  have hlo : (2318 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (2388 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s1 2318 2388 cellsB3_s1_ok x hx hlo hs1
  have hlo : (2388 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (2461 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s2 2388 2461 cellsB3_s2_ok x hx hlo hs2
  have hlo : (2461 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (2532 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s3 2461 2532 cellsB3_s3_ok x hx hlo hs3
  have hlo : (2532 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (2612 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s4 2532 2612 cellsB3_s4_ok x hx hlo hs4
  have hlo : (2612 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB3_s5 2612 2639 cellsB3_s5_ok x hx hlo hhi
private theorem batchB4_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (2639 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3130 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (2724 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s0 2639 2724 cellsB4_s0_ok x hx hlo hs0
  have hlo : (2724 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (2812 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s1 2724 2812 cellsB4_s1_ok x hx hlo hs1
  have hlo : (2812 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (2904 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s2 2812 2904 cellsB4_s2_ok x hx hlo hs2
  have hlo : (2904 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (3001 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s3 2904 3001 cellsB4_s3_ok x hx hlo hs3
  have hlo : (3001 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (3102 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s4 3001 3102 cellsB4_s4_ok x hx hlo hs4
  have hlo : (3102 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB4_s5 3102 3130 cellsB4_s5_ok x hx hlo hhi
private theorem batchB5_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3130 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3360 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (3215 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s0 3130 3215 cellsB5_s0_ok x hx hlo hs0
  have hlo : (3215 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (3303 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB5_s1 3215 3303 cellsB5_s1_ok x hx hlo hs1
  have hlo : (3303 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  exact checkMidCellBatch_sound H hreg hwin cellsB5_s2 3303 3360 cellsB5_s2_ok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (1440 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3360 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (1687 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (1687 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (1952 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (1952 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (2260 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (2260 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (2639 : ℝ) / 16
  · exact batchB3_counted H hreg hwin hx hlo h3
  have hlo : (2639 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  by_cases h4 : Real.log (x : ℝ) ≤ (3130 : ℝ) / 16
  · exact batchB4_counted H hreg hwin hx hlo h4
  have hlo : (3130 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h4).le
  exact batchB5_counted H hreg hwin hx hlo hhi
end MidRegime1
namespace MidRegime2
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem snaps_valid (H : ChenMidRange.GRH) : RegimeSnapValid cfg :=
  regime_streams_sound H cfg headTblT headTblF headMaxTT headMaxTF headTbl_ok hdr_ok gap_ok m0_ok m1_ok
theorem win_valid : winTbl.AllValid := (WinTree.node_valid (WinTree.checkAll_sound winB0 winB0_ok) (WinTree.node_valid (WinTree.checkAll_sound winB1 winB1_ok) (WinTree.checkAll_sound winB2 winB2_ok)))
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3360 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (3940 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (3457 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s0 3360 3457 cellsB0_s0_ok x hx hlo hs0
  have hlo : (3457 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (3560 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s1 3457 3560 cellsB0_s1_ok x hx hlo hs1
  have hlo : (3560 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (3667 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s2 3560 3667 cellsB0_s2_ok x hx hlo hs2
  have hlo : (3667 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (3780 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s3 3667 3780 cellsB0_s3_ok x hx hlo hs3
  have hlo : (3780 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (3899 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s4 3780 3899 cellsB0_s4_ok x hx hlo hs4
  have hlo : (3899 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB0_s5 3899 3940 cellsB0_s5_ok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3940 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (4727 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (4067 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s0 3940 4067 cellsB1_s0_ok x hx hlo hs0
  have hlo : (4067 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (4202 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s1 4067 4202 cellsB1_s1_ok x hx hlo hs1
  have hlo : (4202 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (4343 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s2 4202 4343 cellsB1_s2_ok x hx hlo hs2
  have hlo : (4343 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (4493 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s3 4343 4493 cellsB1_s3_ok x hx hlo hs3
  have hlo : (4493 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (4672 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s4 4493 4672 cellsB1_s4_ok x hx hlo hs4
  have hlo : (4672 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB1_s5 4672 4727 cellsB1_s5_ok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (4727 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (5931 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (4910 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s0 4727 4910 cellsB2_s0_ok x hx hlo hs0
  have hlo : (4910 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (5129 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s1 4910 5129 cellsB2_s1_ok x hx hlo hs1
  have hlo : (5129 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (5337 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s2 5129 5337 cellsB2_s2_ok x hx hlo hs2
  have hlo : (5337 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (5586 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s3 5337 5586 cellsB2_s3_ok x hx hlo hs3
  have hlo : (5586 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (5838 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s4 5586 5838 cellsB2_s4_ok x hx hlo hs4
  have hlo : (5838 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB2_s5 5838 5931 cellsB2_s5_ok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (5931 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (7735 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (6224 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s0 5931 6224 cellsB3_s0_ok x hx hlo hs0
  have hlo : (6224 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (6522 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s1 6224 6522 cellsB3_s1_ok x hx hlo hs1
  have hlo : (6522 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (6841 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s2 6522 6841 cellsB3_s2_ok x hx hlo hs2
  have hlo : (6841 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (7204 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s3 6841 7204 cellsB3_s3_ok x hx hlo hs3
  have hlo : (7204 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (7597 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s4 7204 7597 cellsB3_s4_ok x hx hlo hs4
  have hlo : (7597 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB3_s5 7597 7735 cellsB3_s5_ok x hx hlo hhi
private theorem batchB4_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (7735 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (8640 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (8170 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB4_s0 7735 8170 cellsB4_s0_ok x hx hlo hs0
  have hlo : (8170 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  exact checkMidCellBatch_sound H hreg hwin cellsB4_s1 8170 8640 cellsB4_s1_ok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (3360 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (8640 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (3940 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (3940 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (4727 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (4727 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (5931 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (5931 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (7735 : ℝ) / 16
  · exact batchB3_counted H hreg hwin hx hlo h3
  have hlo : (7735 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  exact batchB4_counted H hreg hwin hx hlo hhi
end MidRegime2
namespace MidRegime3
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem snaps_valid (H : ChenMidRange.GRH) : RegimeSnapValid cfg :=
  regime_streams_sound H cfg headTblT headTblF headMaxTT headMaxTF headTbl_ok hdr_ok gap_ok m0_ok m1_ok
theorem win_valid : winTbl.AllValid := (WinTree.node_valid (WinTree.checkAll_sound winB0 winB0_ok) (WinTree.checkAll_sound winB1 winB1_ok))
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (8640 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (11339 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (9070 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s0 8640 9070 cellsB0_s0_ok x hx hlo hs0
  have hlo : (9070 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (9532 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s1 9070 9532 cellsB0_s1_ok x hx hlo hs1
  have hlo : (9532 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (10027 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s2 9532 10027 cellsB0_s2_ok x hx hlo hs2
  have hlo : (10027 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (10561 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s3 10027 10561 cellsB0_s3_ok x hx hlo hs3
  have hlo : (10561 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (11137 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s4 10561 11137 cellsB0_s4_ok x hx hlo hs4
  have hlo : (11137 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB0_s5 11137 11339 cellsB0_s5_ok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (11339 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (14893 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (11976 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s0 11339 11976 cellsB1_s0_ok x hx hlo hs0
  have hlo : (11976 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (12585 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s1 11976 12585 cellsB1_s1_ok x hx hlo hs1
  have hlo : (12585 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (13281 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s2 12585 13281 cellsB1_s2_ok x hx hlo hs2
  have hlo : (13281 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (13941 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s3 13281 13941 cellsB1_s3_ok x hx hlo hs3
  have hlo : (13941 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (14647 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s4 13941 14647 cellsB1_s4_ok x hx hlo hs4
  have hlo : (14647 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB1_s5 14647 14893 cellsB1_s5_ok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (14893 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (19200 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (15667 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s0 14893 15667 cellsB2_s0_ok x hx hlo hs0
  have hlo : (15667 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (16496 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s1 15667 16496 cellsB2_s1_ok x hx hlo hs1
  have hlo : (16496 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (17384 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s2 16496 17384 cellsB2_s2_ok x hx hlo hs2
  have hlo : (17384 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (18339 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s3 17384 18339 cellsB2_s3_ok x hx hlo hs3
  have hlo : (18339 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  exact checkMidCellBatch_sound H hreg hwin cellsB2_s4 18339 19200 cellsB2_s4_ok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (8640 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (19200 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (11339 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (11339 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (14893 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (14893 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  exact batchB2_counted H hreg hwin hx hlo hhi
end MidRegime3
namespace MidRegime4
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem snaps_valid (H : ChenMidRange.GRH) : RegimeSnapValid cfg :=
  regime_streams_sound H cfg headTblT headTblF headMaxTT headMaxTF headTbl_ok hdr_ok gap_ok m0_ok m1_ok
theorem win_valid : winTbl.AllValid := (WinTree.node_valid (WinTree.checkAll_sound winB0 winB0_ok) (WinTree.checkAll_sound winB1 winB1_ok))
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (19200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (24249 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (20014 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s0 19200 20014 cellsB0_s0_ok x hx hlo hs0
  have hlo : (20014 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (20887 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s1 20014 20887 cellsB0_s1_ok x hx hlo hs1
  have hlo : (20887 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (21774 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s2 20887 21774 cellsB0_s2_ok x hx hlo hs2
  have hlo : (21774 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (22782 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s3 21774 22782 cellsB0_s3_ok x hx hlo hs3
  have hlo : (22782 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (23868 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s4 22782 23868 cellsB0_s4_ok x hx hlo hs4
  have hlo : (23868 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB0_s5 23868 24249 cellsB0_s5_ok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (24249 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (30886 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (25384 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s0 24249 25384 cellsB1_s0_ok x hx hlo hs0
  have hlo : (25384 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (26679 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s1 25384 26679 cellsB1_s1_ok x hx hlo hs1
  have hlo : (26679 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (27843 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s2 26679 27843 cellsB1_s2_ok x hx hlo hs2
  have hlo : (27843 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (29088 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s3 27843 29088 cellsB1_s3_ok x hx hlo hs3
  have hlo : (29088 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (30421 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s4 29088 30421 cellsB1_s4_ok x hx hlo hs4
  have hlo : (30421 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB1_s5 30421 30886 cellsB1_s5_ok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (30886 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (35200 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (32349 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s0 30886 32349 cellsB2_s0_ok x hx hlo hs0
  have hlo : (32349 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (33920 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s1 32349 33920 cellsB2_s1_ok x hx hlo hs1
  have hlo : (33920 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  exact checkMidCellBatch_sound H hreg hwin cellsB2_s2 33920 35200 cellsB2_s2_ok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (19200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (35200 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (24249 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (24249 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (30886 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (30886 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  exact batchB2_counted H hreg hwin hx hlo hhi
end MidRegime4
namespace MidRegime5
open ChenMidRange MidZoneSwarDp MidZoneStreamCheck MidZoneOrdCheck MidZoneSwCheck
theorem snaps_valid (H : ChenMidRange.GRH) : RegimeSnapValid cfg :=
  regime_streams_sound H cfg headTblT headTblF headMaxTT headMaxTF headTbl_ok hdr_ok gap_ok m0_ok m1_ok
theorem win_valid : winTbl.AllValid := (WinTree.node_valid (WinTree.checkAll_sound winB0 winB0_ok) (WinTree.node_valid (WinTree.checkAll_sound winB1 winB1_ok) (WinTree.checkAll_sound winB2 winB2_ok)))
private theorem batchB0_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (35200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (42841 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (36375 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s0 35200 36375 cellsB0_s0_ok x hx hlo hs0
  have hlo : (36375 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (37703 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s1 36375 37703 cellsB0_s1_ok x hx hlo hs1
  have hlo : (37703 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (39207 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s2 37703 39207 cellsB0_s2_ok x hx hlo hs2
  have hlo : (39207 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (40819 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s3 39207 40819 cellsB0_s3_ok x hx hlo hs3
  have hlo : (40819 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (42345 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB0_s4 40819 42345 cellsB0_s4_ok x hx hlo hs4
  have hlo : (42345 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB0_s5 42345 42841 cellsB0_s5_ok x hx hlo hhi
private theorem batchB1_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (42841 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (52584 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (44498 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s0 42841 44498 cellsB1_s0_ok x hx hlo hs0
  have hlo : (44498 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (46148 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s1 44498 46148 cellsB1_s1_ok x hx hlo hs1
  have hlo : (46148 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (47900 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s2 46148 47900 cellsB1_s2_ok x hx hlo hs2
  have hlo : (47900 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (49897 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s3 47900 49897 cellsB1_s3_ok x hx hlo hs3
  have hlo : (49897 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (51891 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB1_s4 49897 51891 cellsB1_s4_ok x hx hlo hs4
  have hlo : (51891 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB1_s5 51891 52584 cellsB1_s5_ok x hx hlo hhi
private theorem batchB2_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (52584 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (66006 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (54754 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s0 52584 54754 cellsB2_s0_ok x hx hlo hs0
  have hlo : (54754 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (57070 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s1 54754 57070 cellsB2_s1_ok x hx hlo hs1
  have hlo : (57070 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  by_cases hs2 : Real.log (x : ℝ) ≤ (59543 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s2 57070 59543 cellsB2_s2_ok x hx hlo hs2
  have hlo : (59543 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs2).le
  by_cases hs3 : Real.log (x : ℝ) ≤ (62188 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s3 59543 62188 cellsB2_s3_ok x hx hlo hs3
  have hlo : (62188 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs3).le
  by_cases hs4 : Real.log (x : ℝ) ≤ (65018 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB2_s4 62188 65018 cellsB2_s4_ok x hx hlo hs4
  have hlo : (65018 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs4).le
  exact checkMidCellBatch_sound H hreg hwin cellsB2_s5 65018 66006 cellsB2_s5_ok x hx hlo hhi
private theorem batchB3_counted (H : ChenMidRange.GRH) (hreg : RegimeSnapValid cfg) (hwin : winTbl.AllValid)
    {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (66006 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (73600 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  by_cases hs0 : Real.log (x : ℝ) ≤ (68758 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s0 66006 68758 cellsB3_s0_ok x hx hlo hs0
  have hlo : (68758 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs0).le
  by_cases hs1 : Real.log (x : ℝ) ≤ (71502 : ℝ) / 16
  · exact checkMidCellBatch_sound H hreg hwin cellsB3_s1 68758 71502 cellsB3_s1_ok x hx hlo hs1
  have hlo : (71502 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp hs1).le
  exact checkMidCellBatch_sound H hreg hwin cellsB3_s2 71502 73600 cellsB3_s2_ok x hx hlo hhi
theorem regime_counted (H : ChenMidRange.GRH) {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x)
    (hlo : (35200 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (73600 : ℝ) / 16) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hreg := snaps_valid H
  have hwin := win_valid
  by_cases h0 : Real.log (x : ℝ) ≤ (42841 : ℝ) / 16
  · exact batchB0_counted H hreg hwin hx hlo h0
  have hlo : (42841 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (52584 : ℝ) / 16
  · exact batchB1_counted H hreg hwin hx hlo h1
  have hlo : (52584 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (66006 : ℝ) / 16
  · exact batchB2_counted H hreg hwin hx hlo h2
  have hlo : (66006 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  exact batchB3_counted H hreg hwin hx hlo hhi
end MidRegime5
namespace MidZone
open ChenMidRange
theorem full_range_counted (H : ChenMidRange.GRH) {x : ℕ}
    (hx : 4 * 10 ^ 20 ≤ x) (hmax : Real.log (x : ℝ) ≤ 4600) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hlo : (759 : ℝ) / 16 ≤ Real.log (x : ℝ) := ChenMidRange.log_lower hx
  have hhi : Real.log (x : ℝ) ≤ (73600 : ℝ) / 16 := by linarith
  by_cases h0 : Real.log (x : ℝ) ≤ (1440 : ℝ) / 16
  · exact MidRegime0.regime_counted H hx hlo h0
  have hlo1 : (1440 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h0).le
  by_cases h1 : Real.log (x : ℝ) ≤ (3360 : ℝ) / 16
  · exact MidRegime1.regime_counted H hx hlo1 h1
  have hlo2 : (3360 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h1).le
  by_cases h2 : Real.log (x : ℝ) ≤ (8640 : ℝ) / 16
  · exact MidRegime2.regime_counted H hx hlo2 h2
  have hlo3 : (8640 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h2).le
  by_cases h3 : Real.log (x : ℝ) ≤ (19200 : ℝ) / 16
  · exact MidRegime3.regime_counted H hx hlo3 h3
  have hlo4 : (19200 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h3).le
  by_cases h4 : Real.log (x : ℝ) ≤ (35200 : ℝ) / 16
  · exact MidRegime4.regime_counted H hx hlo4 h4
  have hlo5 : (35200 : ℝ) / 16 ≤ Real.log (x : ℝ) := (not_le.mp h4).le
  exact MidRegime5.regime_counted H hx hlo5 hhi
end MidZone
private theorem chenMidRangeGrh : (letI := Classical.propDecidable;
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4 * 10 ^ 20 ≤ x → Real.log (x : ℝ) ≤ 4600 → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) := by
  intro hGRH x hx hmax
  letI := Classical.propDecidable
  have heq : ChenMidRange.counted x = (Finset.range (x + 1)).filter (fun p =>
      p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2) := by
    ext p
    simp only [ChenMidRange.counted, Finset.mem_filter]
  rw [← heq]
  exact MidZone.full_range_counted hGRH hx hmax

theorem Conjectures.TwinPrimes.ChenAllRangeGrh : (letI := Classical.propDecidable;
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ k ∈ ([(1, 2), (2, 8), (3, 35), (4, 205), (5, 1224), (6, 8169), (7, 58980), (8, 440312), (9, 3424506), (10, 27412679), (11, 224376048), (12, 1870585220), (13, 15834664872), (14, 135780321665), (15, 1177209242304), (16, 10304195697298), (17, 90948839353159), (18, 808675888577436)] : List (ℕ × ℕ)), k.2 ≤ ((Finset.range (10 ^ k.1)).filter fun p => p.Prime ∧ (p + 2).Prime).card) → ∀ x : ℕ, 3 ≤ x → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) :=
  Conjectures.TwinPrimes.ChenAllRangeReduction chenMidRangeGrh Conjectures.TwinPrimes.ChenTailGrh
