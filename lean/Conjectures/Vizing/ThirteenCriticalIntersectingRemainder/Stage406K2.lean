import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K1

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K4 : links 4 5 deck405 deck406 5500 6875 :=
  checked (n := 2) (len := 1375) (base := 5719) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K5 : links 4 5 deck405 deck406 6875 8250 :=
  checked (n := 2) (len := 1375) (base := 7308) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
