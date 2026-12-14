import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K6

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K14 : links 4 5 deck405 deck406 19250 20625 :=
  checked (n := 2) (len := 1375) (base := 22426) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K15 : links 4 5 deck405 deck406 20625 22000 :=
  checked (n := 2) (len := 1375) (base := 24024) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
