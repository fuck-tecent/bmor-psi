import Conjectures.Tfc.RadiusTraceCertificateLow.DataR16P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap16 : Caps := ⟨10307669/10000000,407287565/81521478,1711633/312500,11449939/5000000⟩
def lst16 : List Slice := slicesDataR16P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok16 : ok rowDataR16P0 cap16 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok16 : TfcLowTail.good (vec rowDataR16P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR16P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order16 : ordered 0 lst16 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum16 : total lst16 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees16 : lst16.all (valid rowDataR16P0) = true := by
  exact goodDataR16P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR16P0 : slicesDataR16P0.all (gate cap16) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates16 : lst16.all (gate cap16) = true := by
  exact kDataR16P0
end LowData
