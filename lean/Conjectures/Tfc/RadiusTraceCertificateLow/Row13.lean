import Conjectures.Tfc.RadiusTraceCertificateLow.DataR13P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR13P1
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap13 : Caps := ⟨2132591/2000000,332287565/81521478,9486833/2000000,845897/400000⟩
def lst13 : List Slice := slicesDataR13P0 ++ slicesDataR13P1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok13 : ok rowDataR13P0 cap13 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok13 : TfcLowTail.good (vec rowDataR13P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR13P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order13 : ordered 0 lst13 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum13 : total lst13 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees13 : lst13.all (valid rowDataR13P0) = true := by
  have hDataR13P0 : slicesDataR13P0.all (valid rowDataR13P0) = true := goodDataR13P0
  have hDataR13P1 : slicesDataR13P1.all (valid rowDataR13P0) = true := goodDataR13P1
  simp only [lst13,List.all_append,hDataR13P0,hDataR13P1,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR13P0 : slicesDataR13P0.all (gate cap13) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR13P1 : slicesDataR13P1.all (gate cap13) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates13 : lst13.all (gate cap13) = true := by
  simp only [lst13,List.all_append,kDataR13P0,kDataR13P1,Bool.true_and]
end LowData
