import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage405K2

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc405K6 : links 4 4 deck404 deck405 4710 5123 :=
  checked (n := 2) (len := 413) (base := 40504) (by decide) (by decide) (by decide +kernel)

theorem cov405 : Covered 4 5 deck405 :=
  cov404.push ((((((arc405K0.join arc405K1).join arc405K2).join arc405K3).join arc405K4).join arc405K5).join arc405K6) (by decide)

end Vizing13Inter
