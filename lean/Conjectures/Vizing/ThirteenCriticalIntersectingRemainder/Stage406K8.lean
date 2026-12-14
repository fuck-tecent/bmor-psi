import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K7

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K16 : links 4 5 deck405 deck406 22000 23375 :=
  checked (n := 2) (len := 1375) (base := 25495) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K17 : links 4 5 deck405 deck406 23375 24750 :=
  checked (n := 2) (len := 1375) (base := 27559) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
