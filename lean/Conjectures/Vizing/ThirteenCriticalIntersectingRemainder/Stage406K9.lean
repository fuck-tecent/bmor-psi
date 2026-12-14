import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K8

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K18 : links 4 5 deck405 deck406 24750 26125 :=
  checked (n := 2) (len := 1375) (base := 29806) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K19 : links 4 5 deck405 deck406 26125 27500 :=
  checked (n := 2) (len := 1375) (base := 32115) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
