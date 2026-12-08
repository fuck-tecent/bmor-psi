import Conjectures.Erdos.P1186.M05

/- M32: FIRST-SLAB PAIR/CZ ROW CHECKS 52..103 (5/6-ROW BATCHED, PACKED FOR POLICY V3.2 <= 64 FILES).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

namespace Erdos1186Port.H2Ex.R2

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb0 : (List.range' 52 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb1 : (List.range' 57 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb2 : (List.range' 62 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb3 : (List.range' 67 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb4 : (List.range' 72 6).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem pairRows52_78 : PairRows 52 78 :=
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb0) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb1) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb2) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb3) <|
  (Erdos1186Port.Kronecker.all_of_range' pb4)
end

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb5 : (List.range' 78 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb6 : (List.range' 83 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb7 : (List.range' 88 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb8 : (List.range' 93 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb9 : (List.range' 98 6).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem pairRows78_104 : PairRows 78 104 :=
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb5) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb6) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb7) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb8) <|
  (Erdos1186Port.Kronecker.all_of_range' pb9)
end

end Erdos1186Port.H2Ex.R2
