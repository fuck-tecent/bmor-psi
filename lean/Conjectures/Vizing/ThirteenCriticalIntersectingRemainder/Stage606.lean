import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Stage605

namespace Vizing13Inter

def pack606K0 : List ℕ := [
]

def deck606 : Deck := sample 0 (pack606K0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem arc606K0 : links 6 5 deck605 deck606 0 872 :=
  checked (n := 2) (len := 872) (base := 0) (by decide) (by decide) (by decide +kernel)

theorem cov606 : Covered 6 6 deck606 :=
  cov605.push arc606K0 (by decide)

end Vizing13Inter
