import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage407K2

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K6 : links 4 6 deck406 deck407 18852 21994 :=
  checked (n := 2) (len := 3142) (base := 8655) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K7 : links 4 6 deck406 deck407 21994 25136 :=
  checked (n := 2) (len := 3142) (base := 10842) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
