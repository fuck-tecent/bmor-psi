import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K4

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K10 : links 4 5 deck405 deck406 13750 15125 :=
  checked (n := 2) (len := 1375) (base := 14690) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K11 : links 4 5 deck405 deck406 15125 16500 :=
  checked (n := 2) (len := 1375) (base := 16486) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
