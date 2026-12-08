import Conjectures.Erdos.P1186.M06

/- M30: HIGH-SLAB TRIANGLE ROW CHECKS 0..129 & PACK CHECKS (5-ROW BATCHED, PACKED FOR POLICY V3.2).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

namespace Erdos1186Port.H3High

open Erdos1186Port.H3Tri

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb0 : (List.range' 0 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb1 : (List.range' 5 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb2 : (List.range' 10 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb3 : (List.range' 15 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb4 : (List.range' 20 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb5 : (List.range' 25 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb6 : (List.range' 30 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb7 : (List.range' 35 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb8 : (List.range' 40 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb9 : (List.range' 45 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb10 : (List.range' 50 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb11 : (List.range' 55 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb12 : (List.range' 60 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem tRows0_65 : Rows indexedRowCheck 0 65 :=
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb0) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb1) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb2) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb3) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb4) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb5) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb6) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb7) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb8) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb9) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb10) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb11) <|
  (Erdos1186Port.Kronecker.all_of_range' tb12)
end

open Erdos1186Port.H3Tri

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb13 : (List.range' 65 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb14 : (List.range' 70 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb15 : (List.range' 75 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb16 : (List.range' 80 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb17 : (List.range' 85 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb18 : (List.range' 90 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb19 : (List.range' 95 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb20 : (List.range' 100 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb21 : (List.range' 105 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb22 : (List.range' 110 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb23 : (List.range' 115 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb24 : (List.range' 120 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem tb25 : (List.range' 125 5).all indexedRowCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem tRows65_130 : Rows indexedRowCheck 65 130 :=
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb13) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb14) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb15) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb16) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb17) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb18) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb19) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb20) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb21) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb22) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb23) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' tb24) <|
  (Erdos1186Port.Kronecker.all_of_range' tb25)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem highBoundCheck : indexedWeightBoundCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem highTriConstCheck : indexedConstantCheck = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem highConstZeroCheck : (highSurplus highTriangles).constant = 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk0 : (List.range' 0 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk1 : (List.range' 10 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk2 : (List.range' 20 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk3 : (List.range' 30 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk4 : (List.range' 40 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk5 : (List.range' 50 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk6 : (List.range' 60 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk7 : (List.range' 70 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk8 : (List.range' 80 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk9 : (List.range' 90 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk10 : (List.range' 100 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk11 : (List.range' 110 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk12 : (List.range' 120 10).all (highPack.check) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem highChk13 : (List.range' 130 1).all (highPack.check) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem highPackAll : ∀ i < 131, highPack.check i = true := by
  intro i hi
  by_cases h_highChk0 : i < 10
  · exact Erdos1186Port.Kronecker.all_of_range' highChk0 i (by omega) h_highChk0
  by_cases h_highChk1 : i < 20
  · exact Erdos1186Port.Kronecker.all_of_range' highChk1 i (by omega) h_highChk1
  by_cases h_highChk2 : i < 30
  · exact Erdos1186Port.Kronecker.all_of_range' highChk2 i (by omega) h_highChk2
  by_cases h_highChk3 : i < 40
  · exact Erdos1186Port.Kronecker.all_of_range' highChk3 i (by omega) h_highChk3
  by_cases h_highChk4 : i < 50
  · exact Erdos1186Port.Kronecker.all_of_range' highChk4 i (by omega) h_highChk4
  by_cases h_highChk5 : i < 60
  · exact Erdos1186Port.Kronecker.all_of_range' highChk5 i (by omega) h_highChk5
  by_cases h_highChk6 : i < 70
  · exact Erdos1186Port.Kronecker.all_of_range' highChk6 i (by omega) h_highChk6
  by_cases h_highChk7 : i < 80
  · exact Erdos1186Port.Kronecker.all_of_range' highChk7 i (by omega) h_highChk7
  by_cases h_highChk8 : i < 90
  · exact Erdos1186Port.Kronecker.all_of_range' highChk8 i (by omega) h_highChk8
  by_cases h_highChk9 : i < 100
  · exact Erdos1186Port.Kronecker.all_of_range' highChk9 i (by omega) h_highChk9
  by_cases h_highChk10 : i < 110
  · exact Erdos1186Port.Kronecker.all_of_range' highChk10 i (by omega) h_highChk10
  by_cases h_highChk11 : i < 120
  · exact Erdos1186Port.Kronecker.all_of_range' highChk11 i (by omega) h_highChk11
  by_cases h_highChk12 : i < 130
  · exact Erdos1186Port.Kronecker.all_of_range' highChk12 i (by omega) h_highChk12
  by_cases h_highChk13 : i < 131
  · exact Erdos1186Port.Kronecker.all_of_range' highChk13 i (by omega) h_highChk13
  omega
end

end Erdos1186Port.H3High
