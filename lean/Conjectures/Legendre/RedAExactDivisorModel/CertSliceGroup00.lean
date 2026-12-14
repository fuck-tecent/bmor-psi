import Conjectures.Legendre.RedAExactDivisorModel.CertSliceReady

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem ready0_0 : readyCheck 0 0 = true := by decide +kernel

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem readyGroup1_126 : CheckedBetween 1 126 140 := by
  intro y hy hz
  interval_cases y <;> decide +kernel

end LegendreFloor.RedA.Cert
