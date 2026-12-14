import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage506K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc506K2 : links 5 5 deck505 deck506 6284 7614 :=
  checked (n := 2) (len := 1330) (base := 1137) (by decide) (by decide) (by decide +kernel)

theorem cov506 : Covered 5 6 deck506 :=
  cov505.push ((arc506K0.join arc506K1).join arc506K2) (by decide)

end Vizing13Inter
