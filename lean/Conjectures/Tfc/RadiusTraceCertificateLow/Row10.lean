import Conjectures.Tfc.RadiusTraceCertificateLow.DataR10P0
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR10P1
import Conjectures.Tfc.RadiusTraceCertificateLow.DataR10P2
import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Aggregation
import Conjectures.Tfc.RadiusTraceCertificateLow.Tail

open LowFixed LowTree LowCaps LowMain LowSum
namespace LowData
def cap10 : Caps := ⟨1110409/1000000,257287565/81521478,19364917/5000000,3760603/2000000⟩
def lst10 : List Slice := slicesDataR10P0 ++ slicesDataR10P1 ++ slicesDataR10P2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem capok10 : ok rowDataR10P0 cap10 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tailok10 : TfcLowTail.good (vec rowDataR10P0) := by
  norm_num [TfcLowTail.good, vec, rowDataR10P0, Q, CertBox.Δ]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem order10 : ordered 0 lst10 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem sum10 : total lst10 + (3045/1073741824:ℚ) ≤ 887299559/1000000000 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem trees10 : lst10.all (valid rowDataR10P0) = true := by
  have hDataR10P0 : slicesDataR10P0.all (valid rowDataR10P0) = true := goodDataR10P0
  have hDataR10P1 : slicesDataR10P1.all (valid rowDataR10P0) = true := goodDataR10P1
  have hDataR10P2 : slicesDataR10P2.all (valid rowDataR10P0) = true := goodDataR10P2
  simp only [lst10,List.all_append,hDataR10P0,hDataR10P1,hDataR10P2,Bool.true_and]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR10P0 : slicesDataR10P0.all (gate cap10) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR10P1 : slicesDataR10P1.all (gate cap10) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem kDataR10P2 : slicesDataR10P2.all (gate cap10) = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem gates10 : lst10.all (gate cap10) = true := by
  simp only [lst10,List.all_append,kDataR10P0,kDataR10P1,kDataR10P2,Bool.true_and]
end LowData
