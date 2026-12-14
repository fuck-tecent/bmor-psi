import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage406K9

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K20 : links 4 5 deck405 deck406 27500 28875 :=
  checked (n := 2) (len := 1375) (base := 34258) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc406K21 : links 4 5 deck405 deck406 28875 30250 :=
  checked (n := 2) (len := 1375) (base := 35418) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
