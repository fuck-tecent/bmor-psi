import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage411K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc411K3 : links 4 10 deck410 deck411 33000 39035 :=
  checked (n := 2) (len := 6035) (base := 5218) (by decide) (by decide) (by decide +kernel)

theorem cov411 : Covered 4 11 deck411 :=
  cov410.push (((arc411K0.join arc411K1).join arc411K2).join arc411K3) (by decide)

end Vizing13Inter
