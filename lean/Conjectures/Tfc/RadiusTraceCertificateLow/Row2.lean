import Conjectures.Tfc.RadiusTraceCertificateLow.DataR2P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap2 : Caps := ⟨11285553/10000000,232287565/81521478,19364917/5000000,8891397/5000000⟩
def lst2 : List Slice := slicesDataR2P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok2 : ok rowDataR2P0 cap2 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok2 : TfcLowTail.good (vec rowDataR2P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR2P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order2 : ordered 0 lst2 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum2 : total lst2 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees2 : lst2.all (valid rowDataR2P0) = true := by
  exact goodDataR2P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR2P0 : slicesDataR2P0.all (gate cap2) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates2 : lst2.all (gate cap2) = true := by
  exact kDataR2P0
end LowData
