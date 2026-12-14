import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K10

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K22 : links 4 5 deck405 deck406 30250 31625 :=
  checked (n := 2) (len := 1375) (base := 37098) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K23 : links 4 5 deck405 deck406 31625 33000 :=
  checked (n := 2) (len := 1375) (base := 39004) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
