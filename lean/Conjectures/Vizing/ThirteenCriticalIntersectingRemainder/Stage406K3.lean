import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K2

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K6 : links 4 5 deck405 deck406 8250 9625 :=
  checked (n := 2) (len := 1375) (base := 8300) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K7 : links 4 5 deck405 deck406 9625 11000 :=
  checked (n := 2) (len := 1375) (base := 9583) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
