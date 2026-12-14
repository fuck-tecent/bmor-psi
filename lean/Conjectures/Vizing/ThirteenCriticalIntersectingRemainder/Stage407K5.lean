import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage407K4

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K10 : links 4 6 deck406 deck407 31420 34562 :=
  checked (n := 2) (len := 3142) (base := 18166) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K11 : links 4 6 deck406 deck407 34562 37704 :=
  checked (n := 2) (len := 3142) (base := 20866) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
