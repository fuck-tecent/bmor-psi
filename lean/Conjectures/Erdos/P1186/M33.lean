import Conjectures.Erdos.P1186.M05

/- M33: FIRST-SLAB PAIR/CZ ROW CHECKS 104..129 (5/6-ROW BATCHED, PACKED FOR POLICY V3.2 <= 64 FILES).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

namespace Erdos1186Port.H2Ex.R2

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb0 : (List.range' 104 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb1 : (List.range' 109 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb2 : (List.range' 114 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb3 : (List.range' 119 5).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem pb4 : (List.range' 124 6).all pairRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem pairRows104_130 : PairRows 104 130 :=
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb0) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb1) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb2) <|
  pairRowsAppend (Erdos1186Port.Kronecker.all_of_range' pb3) <|
  (Erdos1186Port.Kronecker.all_of_range' pb4)
end

end Erdos1186Port.H2Ex.R2
