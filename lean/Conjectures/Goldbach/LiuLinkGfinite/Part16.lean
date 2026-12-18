import Conjectures.Goldbach.LiuLinkGfinite.Part8

namespace LiuCert

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem block16 : good 16000000 1000550 := by decide +kernel

end LiuCert
