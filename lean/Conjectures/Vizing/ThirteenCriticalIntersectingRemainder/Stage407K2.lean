import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage407K1

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K4 : links 4 6 deck406 deck407 12568 15710 :=
  checked (n := 2) (len := 3142) (base := 6020) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K5 : links 4 6 deck406 deck407 15710 18852 :=
  checked (n := 2) (len := 3142) (base := 7156) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
