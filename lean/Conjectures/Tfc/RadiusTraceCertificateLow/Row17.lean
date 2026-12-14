import Conjectures.Tfc.RadiusTraceCertificateLow.DataR17P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap17 : Caps := ⟨1020091/1000000,144095855/27173826,14252193/2500000,23403473/10000000⟩
def lst17 : List Slice := slicesDataR17P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok17 : ok rowDataR17P0 cap17 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok17 : TfcLowTail.good (vec rowDataR17P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR17P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order17 : ordered 0 lst17 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum17 : total lst17 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees17 : lst17.all (valid rowDataR17P0) = true := by
  exact goodDataR17P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR17P0 : slicesDataR17P0.all (gate cap17) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates17 : lst17.all (gate cap17) = true := by
  exact kDataR17P0
end LowData
