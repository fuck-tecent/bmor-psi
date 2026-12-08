import Conjectures.Erdos.P1186.M06

/- M29: HIGH-SLAB ROW CHECKS 66..130 (4/5-ROW BATCHED, PACKED FOR POLICY V3.2 <= 64 FILES).
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES/ERDOS/P1186.LEAN. -/

namespace Erdos1186Port.H3High

section
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db0 : (List.range' 66 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db1 : (List.range' 71 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db2 : (List.range' 76 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db3 : (List.range' 81 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db4 : (List.range' 86 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db5 : (List.range' 91 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db6 : (List.range' 95 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem dRows66_99 : Rows highRow 66 99 :=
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
private theorem db7 : (List.range' 99 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db8 : (List.range' 104 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db9 : (List.range' 109 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db10 : (List.range' 114 5).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db11 : (List.range' 119 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db12 : (List.range' 123 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem db13 : (List.range' 127 4).all highRow = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem dRows99_131 : Rows highRow 99 131 :=
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db7) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db8) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db9) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db10) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db11) <|
  rowsAppend (Erdos1186Port.Kronecker.all_of_range' db12) <|
  (Erdos1186Port.Kronecker.all_of_range' db13)
end

end Erdos1186Port.H3High
