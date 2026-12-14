import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K2 : links 4 5 deck405 deck406 2750 4125 :=
  checked (n := 2) (len := 1375) (base := 2893) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K3 : links 4 5 deck405 deck406 4125 5500 :=
  checked (n := 2) (len := 1375) (base := 4254) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
