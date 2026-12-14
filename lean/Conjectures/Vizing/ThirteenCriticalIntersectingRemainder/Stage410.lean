import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage410K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc410K3 : links 4 9 deck409 deck410 33000 36479 :=
  checked (n := 2) (len := 3479) (base := 35249) (by decide) (by decide) (by decide +kernel)

theorem cov410 : Covered 4 10 deck410 :=
  cov409.push (((arc410K0.join arc410K1).join arc410K2).join arc410K3) (by decide)

end Vizing13Inter
