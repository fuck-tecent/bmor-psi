import Conjectures.Legendre.RedAExactDivisorModel.CertSliceReady

namespace LegendreFloor.RedA.Cert

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem readyGroup2_252 : CheckedBetween 2 252 266 := by
  intro y hy hz
  interval_cases y <;> decide +kernel

end LegendreFloor.RedA.Cert
