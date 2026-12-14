import Conjectures.Tfc.RadiusTraceCertificateLow.DataR1P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap1 : Caps := ⟨470419/400000,182287565/81521478,31622777/10000000,14953487/10000000⟩
def lst1 : List Slice := slicesDataR1P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok1 : ok rowDataR1P0 cap1 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok1 : TfcLowTail.good (vec rowDataR1P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR1P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order1 : ordered 0 lst1 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum1 : total lst1 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees1 : lst1.all (valid rowDataR1P0) = true := by
  exact goodDataR1P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR1P0 : slicesDataR1P0.all (gate cap1) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates1 : lst1.all (gate cap1) = true := by
  exact kDataR1P0
end LowData
