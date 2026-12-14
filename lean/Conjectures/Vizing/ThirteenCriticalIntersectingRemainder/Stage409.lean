import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage409K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc409K3 : links 4 8 deck408 deck409 21999 29332 :=
  checked (n := 2) (len := 7333) (base := 23612) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc409K4 : links 4 8 deck408 deck409 29332 34397 :=
  checked (n := 2) (len := 5065) (base := 31180) (by decide) (by decide) (by decide +kernel)

theorem cov409 : Covered 4 9 deck409 :=
  cov408.push ((((arc409K0.join arc409K1).join arc409K2).join arc409K3).join arc409K4) (by decide)

end Vizing13Inter
