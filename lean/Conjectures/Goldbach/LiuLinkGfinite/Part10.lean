import Conjectures.Goldbach.LiuLinkGfinite.Part2

namespace LiuCert

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem block10 : good 10000000 1000550 := by decide +kernel

end LiuCert
