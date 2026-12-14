import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage408K1

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc408K6 : links 4 7 deck407 deck408 26400 30800 :=
  checked (n := 2) (len := 4400) (base := 25929) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc408K7 : links 4 7 deck407 deck408 30800 34273 :=
  checked (n := 2) (len := 3473) (base := 30957) (by decide) (by decide) (by decide +kernel)

theorem cov408 : Covered 4 8 deck408 :=
  cov407.push (((((((arc408K0.join arc408K1).join arc408K2).join arc408K3).join arc408K4).join arc408K5).join arc408K6).join arc408K7) (by decide)

end Vizing13Inter
