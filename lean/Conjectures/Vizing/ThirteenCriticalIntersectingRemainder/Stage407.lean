import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage407K7

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K16 : links 4 6 deck406 deck407 50272 53414 :=
  checked (n := 2) (len := 3142) (base := 30734) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K17 : links 4 6 deck406 deck407 53414 54179 :=
  checked (n := 2) (len := 765) (base := 33564) (by decide) (by decide) (by decide +kernel)

theorem cov407 : Covered 4 7 deck407 :=
  cov406.push (((((((((((((((((arc407K0.join arc407K1).join arc407K2).join arc407K3).join arc407K4).join arc407K5).join arc407K6).join arc407K7).join arc407K8).join arc407K9).join arc407K10).join arc407K11).join arc407K12).join arc407K13).join arc407K14).join arc407K15).join arc407K16).join arc407K17) (by decide)

end Vizing13Inter
