import Conjectures.Tfc.RadiusTraceCertificateLow.DataR15P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap15 : Caps := ⟨1302447/1250000,382287565/81521478,52440443/10000000,22360679/10000000⟩
def lst15 : List Slice := slicesDataR15P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok15 : ok rowDataR15P0 cap15 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok15 : TfcLowTail.good (vec rowDataR15P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR15P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order15 : ordered 0 lst15 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum15 : total lst15 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees15 : lst15.all (valid rowDataR15P0) = true := by
  exact goodDataR15P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR15P0 : slicesDataR15P0.all (gate cap15) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates15 : lst15.all (gate cap15) = true := by
  exact kDataR15P0
end LowData
