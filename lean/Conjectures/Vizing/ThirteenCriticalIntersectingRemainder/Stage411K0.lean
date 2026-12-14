import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Terminal
import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage410

namespace Vizing13Inter

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc411K0 : links 4 10 deck410 deck411 0 11000 :=
  checked (n := 2) (len := 11000) (base := 0) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc411K1 : links 4 10 deck410 deck411 11000 22000 :=
  checked (n := 2) (len := 11000) (base := 1870) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc411K2 : links 4 10 deck410 deck411 22000 33000 :=
  checked (n := 2) (len := 11000) (base := 3537) (by decide) (by decide) (by decide +kernel)


end Vizing13Inter
