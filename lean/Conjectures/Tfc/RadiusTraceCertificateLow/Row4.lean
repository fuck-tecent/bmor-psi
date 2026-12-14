import Conjectures.Tfc.RadiusTraceCertificateLow.DataR4P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap4 : Caps := ⟨2132591/2000000,332287565/81521478,50000001/10000000,845897/400000⟩
def lst4 : List Slice := slicesDataR4P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok4 : ok rowDataR4P0 cap4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok4 : TfcLowTail.good (vec rowDataR4P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR4P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order4 : ordered 0 lst4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum4 : total lst4 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees4 : lst4.all (valid rowDataR4P0) = true := by
  exact goodDataR4P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR4P0 : slicesDataR4P0.all (gate cap4) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates4 : lst4.all (gate cap4) = true := by
  exact kDataR4P0
end LowData
