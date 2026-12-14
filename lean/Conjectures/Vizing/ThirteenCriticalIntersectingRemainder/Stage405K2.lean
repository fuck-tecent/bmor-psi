import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage405K1

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc405K4 : links 4 4 deck404 deck405 3140 3925 :=
  checked (n := 2) (len := 785) (base := 27192) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc405K5 : links 4 4 deck404 deck405 3925 4710 :=
  checked (n := 2) (len := 785) (base := 34464) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
