import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K3

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K8 : links 4 5 deck405 deck406 11000 12375 :=
  checked (n := 2) (len := 1375) (base := 11126) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K9 : links 4 5 deck405 deck406 12375 13750 :=
  checked (n := 2) (len := 1375) (base := 12740) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
