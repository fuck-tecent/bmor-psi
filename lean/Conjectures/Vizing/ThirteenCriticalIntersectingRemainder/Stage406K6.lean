import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K5

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K12 : links 4 5 deck405 deck406 16500 17875 :=
  checked (n := 2) (len := 1375) (base := 18216) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K13 : links 4 5 deck405 deck406 17875 19250 :=
  checked (n := 2) (len := 1375) (base := 20501) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
