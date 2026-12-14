import Conjectures.Tfc.RadiusTraceCertificateLow.DataR14P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap14 : Caps := ⟨10537587/10000000,119095855/27173826,50000001/10000000,4355877/2000000⟩
def lst14 : List Slice := slicesDataR14P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok14 : ok rowDataR14P0 cap14 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok14 : TfcLowTail.good (vec rowDataR14P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR14P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order14 : ordered 0 lst14 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum14 : total lst14 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees14 : lst14.all (valid rowDataR14P0) = true := by
  exact goodDataR14P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR14P0 : slicesDataR14P0.all (gate cap14) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates14 : lst14.all (gate cap14) = true := by
  exact kDataR14P0
end LowData
