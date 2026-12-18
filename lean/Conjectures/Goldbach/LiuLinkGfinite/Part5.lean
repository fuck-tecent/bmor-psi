import Conjectures.Goldbach.LiuLinkGfinite.Masks

namespace LiuCert

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem block5 : good 5000000 1000550 := by decide +kernel

end LiuCert
