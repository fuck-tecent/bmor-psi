import Conjectures.Goldbach.LiuLinkGfinite.Part16

namespace LiuCert

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem block24 : good 24000000 1000550 := by decide +kernel

end LiuCert
