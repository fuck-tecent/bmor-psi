import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage505K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc505K2 : links 5 4 deck504 deck505 4608 6912 :=
  checked (n := 2) (len := 2304) (base := 4596) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc505K3 : links 5 4 deck504 deck505 6912 8361 :=
  checked (n := 2) (len := 1449) (base := 6660) (by decide) (by decide) (by decide +kernel)

theorem cov505 : Covered 5 5 deck505 :=
  cov504.push (((arc505K0.join arc505K1).join arc505K2).join arc505K3) (by decide)

end Vizing13Inter
