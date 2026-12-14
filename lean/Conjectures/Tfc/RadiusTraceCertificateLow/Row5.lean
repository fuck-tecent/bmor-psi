import Conjectures.Tfc.RadiusTraceCertificateLow.DataR5P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap5 : Caps := ⟨1302447/1250000,382287565/81521478,1711633/312500,22360679/10000000⟩
def lst5 : List Slice := slicesDataR5P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok5 : ok rowDataR5P0 cap5 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok5 : TfcLowTail.good (vec rowDataR5P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR5P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order5 : ordered 0 lst5 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum5 : total lst5 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees5 : lst5.all (valid rowDataR5P0) = true := by
  exact goodDataR5P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR5P0 : slicesDataR5P0.all (gate cap5) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates5 : lst5.all (gate cap5) = true := by
  exact kDataR5P0
end LowData
