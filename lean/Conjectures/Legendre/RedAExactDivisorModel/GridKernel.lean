import Conjectures.Legendre.RedAExactDivisorModel.GridPacked
import Conjectures.Legendre.RedAExactDivisorModel.GridTable

namespace LegendreFloor.RedGrid

open Pack

def tableTest (a b : ℕ × ℕ) : Bool :=
  let c := vLateLast b.1 b.2
  decide (sectionBits 65 0 H a.1 = dataEarlyU) &&
  decide (sectionBits 65 0 H a.2 = dataEarlyL) &&
  decide (sectionBits 65 0 H b.1 = dataMidU) &&
  decide (sectionBits 65 0 H b.2 = dataMidL) &&
  decide (c.1 = dataLastL) &&
  decide (c.2 = dataLastP)

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem tableTest_ok : tableTest (vRun seed (9*K/100-2)) (vRun seed (M-2)) = true := by
  decide +kernel

end LegendreFloor.RedGrid
