import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage408K0

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc408K3 : links 4 7 deck407 deck408 13200 17600 :=
  checked (n := 2) (len := 4400) (base := 12072) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc408K4 : links 4 7 deck407 deck408 17600 22000 :=
  checked (n := 2) (len := 4400) (base := 17094) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc408K5 : links 4 7 deck407 deck408 22000 26400 :=
  checked (n := 2) (len := 4400) (base := 21524) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
