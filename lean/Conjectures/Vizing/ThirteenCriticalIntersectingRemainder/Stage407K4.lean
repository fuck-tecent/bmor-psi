import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage407K3

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K8 : links 4 6 deck406 deck407 25136 28278 :=
  checked (n := 2) (len := 3142) (base := 12833) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc407K9 : links 4 6 deck406 deck407 28278 31420 :=
  checked (n := 2) (len := 3142) (base := 15190) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
