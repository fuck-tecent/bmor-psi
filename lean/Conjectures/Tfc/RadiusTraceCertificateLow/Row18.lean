import Conjectures.Tfc.RadiusTraceCertificateLow.DataR18P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap18 : Caps := ⟨10098553/10000000,457287565/81521478,29580399/5000000,23876509/10000000⟩
def lst18 : List Slice := slicesDataR18P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok18 : ok rowDataR18P0 cap18 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok18 : TfcLowTail.good (vec rowDataR18P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR18P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order18 : ordered 0 lst18 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum18 : total lst18 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees18 : lst18.all (valid rowDataR18P0) = true := by
  exact goodDataR18P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR18P0 : slicesDataR18P0.all (gate cap18) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates18 : lst18.all (gate cap18) = true := by
  exact kDataR18P0
end LowData
