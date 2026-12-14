import Conjectures.Tfc.RadiusTraceCertificateLow.DataR3P0
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap3 : Caps := ⟨5471621/5000000,10455095/3019314,559017/125000,2459987/1250000⟩
def lst3 : List Slice := slicesDataR3P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok3 : ok rowDataR3P0 cap3 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok3 : TfcLowTail.good (vec rowDataR3P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR3P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order3 : ordered 0 lst3 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum3 : total lst3 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees3 : lst3.all (valid rowDataR3P0) = true := by
  exact goodDataR3P0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR3P0 : slicesDataR3P0.all (gate cap3) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates3 : lst3.all (gate cap3) = true := by
  exact kDataR3P0
end LowData
