import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K12

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K26 : links 4 5 deck405 deck406 35750 37125 :=
  checked (n := 2) (len := 1375) (base := 44074) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K27 : links 4 5 deck405 deck406 37125 38500 :=
  checked (n := 2) (len := 1375) (base := 45743) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
