import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K13

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K28 : links 4 5 deck405 deck406 38500 39875 :=
  checked (n := 2) (len := 1375) (base := 47351) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K29 : links 4 5 deck405 deck406 39875 41250 :=
  checked (n := 2) (len := 1375) (base := 49738) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
