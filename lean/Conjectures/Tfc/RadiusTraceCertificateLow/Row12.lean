import Conjectures.Tfc.RadiusTraceCertificateLow.DataR12P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR12P1
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap12 : Caps := ⟨10797377/10000000,307287565/81521478,559017/125000,20453117/10000000⟩
def lst12 : List Slice := slicesDataR12P0 ++ slicesDataR12P1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok12 : ok rowDataR12P0 cap12 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok12 : TfcLowTail.good (vec rowDataR12P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR12P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order12 : ordered 0 lst12 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum12 : total lst12 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees12 : lst12.all (valid rowDataR12P0) = true := by
  have hDataR12P0 : slicesDataR12P0.all (valid rowDataR12P0) = true := goodDataR12P0
  have hDataR12P1 : slicesDataR12P1.all (valid rowDataR12P0) = true := goodDataR12P1
  simp only [lst12,List.all_append,hDataR12P0,hDataR12P1,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR12P0 : slicesDataR12P0.all (gate cap12) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR12P1 : slicesDataR12P1.all (gate cap12) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates12 : lst12.all (gate cap12) = true := by
  simp only [lst12,List.all_append,kDataR12P0,kDataR12P1,Bool.true_and]
end LowData
