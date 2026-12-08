import Conjectures.Erdos.P1186.M06

/- M28: HIGH-SLAB ROW CHECKS 0..65 (4/5-ROW BATCHED, PACKED FOR POLICY V3.2 <= 64 FILES).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

namespace Erdos1186Port.H3High

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db0 : (List.range' 0 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db1 : (List.range' 5 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db2 : (List.range' 10 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db3 : (List.range' 15 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db4 : (List.range' 20 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db5 : (List.range' 25 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db6 : (List.range' 29 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem dRows0_33 : Rows highRow 0 33 :=
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db0) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db1) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db2) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db3) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db4) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db5) <|
  (Erdos1186Port.Kronecker.all_of_range' db6)
end

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db7 : (List.range' 33 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db8 : (List.range' 38 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db9 : (List.range' 43 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db10 : (List.range' 48 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db11 : (List.range' 53 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db12 : (List.range' 58 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db13 : (List.range' 62 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem dRows33_66 : Rows highRow 33 66 :=
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db7) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db8) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db9) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db10) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db11) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db12) <|
  (Erdos1186Port.Kronecker.all_of_range' db13)
end

end Erdos1186Port.H3High
