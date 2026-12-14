import Conjectures.Tfc.RadiusTraceCertificateLow.DataR8P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR8P1
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR8P2
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR8P3
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap8 : Caps := ⟨917/800,69095855/27173826,31622777/10000000,8274377/5000000⟩
def lst8 : List Slice := slicesDataR8P0 ++ slicesDataR8P1 ++ slicesDataR8P2 ++ slicesDataR8P3
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok8 : ok rowDataR8P0 cap8 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok8 : TfcLowTail.good (vec rowDataR8P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR8P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order8 : ordered 0 lst8 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum8 : total lst8 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees8 : lst8.all (valid rowDataR8P0) = true := by
  have hDataR8P0 : slicesDataR8P0.all (valid rowDataR8P0) = true := goodDataR8P0
  have hDataR8P1 : slicesDataR8P1.all (valid rowDataR8P0) = true := goodDataR8P1
  have hDataR8P2 : slicesDataR8P2.all (valid rowDataR8P0) = true := goodDataR8P2
  have hDataR8P3 : slicesDataR8P3.all (valid rowDataR8P0) = true := goodDataR8P3
  simp only [lst8,List.all_append,hDataR8P0,hDataR8P1,hDataR8P2,hDataR8P3,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR8P0 : slicesDataR8P0.all (gate cap8) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR8P1 : slicesDataR8P1.all (gate cap8) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR8P2 : slicesDataR8P2.all (gate cap8) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR8P3 : slicesDataR8P3.all (gate cap8) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates8 : lst8.all (gate cap8) = true := by
  simp only [lst8,List.all_append,kDataR8P0,kDataR8P1,kDataR8P2,kDataR8P3,Bool.true_and]
end LowData
