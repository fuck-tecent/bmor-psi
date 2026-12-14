import Conjectures.Tfc.RadiusTraceCertificateLow.DataR6P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap6 : Caps := ⟨1020091/1000000,144095855/27173826,29580399/5000000,23403473/10000000⟩
def lst6 : List Slice := slicesDataR6P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok6 : ok rowDataR6P0 cap6 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok6 : TfcLowTail.good (vec rowDataR6P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR6P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order6 : ordered 0 lst6 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum6 : total lst6 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees6 : lst6.all (valid rowDataR6P0) = true := by
  exact goodDataR6P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR6P0 : slicesDataR6P0.all (gate cap6) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates6 : lst6.all (gate cap6) = true := by
  exact kDataR6P0
end LowData
