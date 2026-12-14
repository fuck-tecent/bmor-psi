import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage506

namespace Vizing13Inter

def pack507K0 : List ℕ := [
]

def deck507 : Deck := sample 0 (pack507K0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc507K0 : links 5 6 deck506 deck507 0 1313 :=
  checked (n := 2) (len := 1313) (base := 0) (by decide) (by decide) (by decide +kernel)

theorem cov507 : Covered 5 7 deck507 :=
  cov506.push arc507K0 (by decide)

end Vizing13Inter
