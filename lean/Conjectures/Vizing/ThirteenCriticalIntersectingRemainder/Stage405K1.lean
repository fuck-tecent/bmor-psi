import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage405K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc405K2 : links 4 4 deck404 deck405 1570 2355 :=
  checked (n := 2) (len := 785) (base := 12998) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc405K3 : links 4 4 deck404 deck405 2355 3140 :=
  checked (n := 2) (len := 785) (base := 19950) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
