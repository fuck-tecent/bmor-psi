import Conjectures.Tfc.RadiusTraceCertificateLow.DataR9P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR9P1
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR9P2
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR9P3
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap9 : Caps := ⟨11285553/10000000,232287565/81521478,1767767/500000,8891397/5000000⟩
def lst9 : List Slice := slicesDataR9P0 ++ slicesDataR9P1 ++ slicesDataR9P2 ++ slicesDataR9P3
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok9 : ok rowDataR9P0 cap9 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok9 : TfcLowTail.good (vec rowDataR9P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR9P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order9 : ordered 0 lst9 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum9 : total lst9 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees9 : lst9.all (valid rowDataR9P0) = true := by
  have hDataR9P0 : slicesDataR9P0.all (valid rowDataR9P0) = true := goodDataR9P0
  have hDataR9P1 : slicesDataR9P1.all (valid rowDataR9P0) = true := goodDataR9P1
  have hDataR9P2 : slicesDataR9P2.all (valid rowDataR9P0) = true := goodDataR9P2
  have hDataR9P3 : slicesDataR9P3.all (valid rowDataR9P0) = true := goodDataR9P3
  simp only [lst9,List.all_append,hDataR9P0,hDataR9P1,hDataR9P2,hDataR9P3,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR9P0 : slicesDataR9P0.all (gate cap9) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR9P1 : slicesDataR9P1.all (gate cap9) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR9P2 : slicesDataR9P2.all (gate cap9) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR9P3 : slicesDataR9P3.all (gate cap9) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates9 : lst9.all (gate cap9) = true := by
  simp only [lst9,List.all_append,kDataR9P0,kDataR9P1,kDataR9P2,kDataR9P3,Bool.true_and]
end LowData
