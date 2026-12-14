import Conjectures.Tfc.RadiusTraceCertificateLow.DataR7P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR7P1
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR7P2
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR7P3
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR7P4
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR7P5
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap7 : Caps := ⟨917/800,182287565/81521478,1711633/625000,14953487/10000000⟩
def lst7 : List Slice := slicesDataR7P0 ++ slicesDataR7P1 ++ slicesDataR7P2 ++ slicesDataR7P3 ++ slicesDataR7P4 ++ slicesDataR7P5
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok7 : ok rowDataR7P0 cap7 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok7 : TfcLowTail.good (vec rowDataR7P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR7P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order7 : ordered 0 lst7 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum7 : total lst7 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees7 : lst7.all (valid rowDataR7P0) = true := by
  have hDataR7P0 : slicesDataR7P0.all (valid rowDataR7P0) = true := goodDataR7P0
  have hDataR7P1 : slicesDataR7P1.all (valid rowDataR7P0) = true := goodDataR7P1
  have hDataR7P2 : slicesDataR7P2.all (valid rowDataR7P0) = true := goodDataR7P2
  have hDataR7P3 : slicesDataR7P3.all (valid rowDataR7P0) = true := goodDataR7P3
  have hDataR7P4 : slicesDataR7P4.all (valid rowDataR7P0) = true := goodDataR7P4
  have hDataR7P5 : slicesDataR7P5.all (valid rowDataR7P0) = true := goodDataR7P5
  simp only [lst7,List.all_append,hDataR7P0,hDataR7P1,hDataR7P2,hDataR7P3,hDataR7P4,hDataR7P5,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR7P0 : slicesDataR7P0.all (gate cap7) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR7P1 : slicesDataR7P1.all (gate cap7) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR7P2 : slicesDataR7P2.all (gate cap7) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR7P3 : slicesDataR7P3.all (gate cap7) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR7P4 : slicesDataR7P4.all (gate cap7) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR7P5 : slicesDataR7P5.all (gate cap7) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates7 : lst7.all (gate cap7) = true := by
  simp only [lst7,List.all_append,kDataR7P0,kDataR7P1,kDataR7P2,kDataR7P3,kDataR7P4,kDataR7P5,Bool.true_and]
end LowData
