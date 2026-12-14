import Conjectures.Tfc.RadiusTraceCertificateLow.DataR11P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR11P1
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap11 : Caps := ⟨5471621/5000000,10455095/3019314,20916501/5000000,2459987/1250000⟩
def lst11 : List Slice := slicesDataR11P0 ++ slicesDataR11P1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok11 : ok rowDataR11P0 cap11 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok11 : TfcLowTail.good (vec rowDataR11P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR11P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order11 : ordered 0 lst11 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum11 : total lst11 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees11 : lst11.all (valid rowDataR11P0) = true := by
  have hDataR11P0 : slicesDataR11P0.all (valid rowDataR11P0) = true := goodDataR11P0
  have hDataR11P1 : slicesDataR11P1.all (valid rowDataR11P0) = true := goodDataR11P1
  simp only [lst11,List.all_append,hDataR11P0,hDataR11P1,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR11P0 : slicesDataR11P0.all (gate cap11) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR11P1 : slicesDataR11P1.all (gate cap11) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates11 : lst11.all (gate cap11) = true := by
  simp only [lst11,List.all_append,kDataR11P0,kDataR11P1,Bool.true_and]
end LowData
