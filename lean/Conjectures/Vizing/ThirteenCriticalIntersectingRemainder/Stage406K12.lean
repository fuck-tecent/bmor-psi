import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K11

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K24 : links 4 5 deck405 deck406 33000 34375 :=
  checked (n := 2) (len := 1375) (base := 40829) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K25 : links 4 5 deck405 deck406 34375 35750 :=
  checked (n := 2) (len := 1375) (base := 43151) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
