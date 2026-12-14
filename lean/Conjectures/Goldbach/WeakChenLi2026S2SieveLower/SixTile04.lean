import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [25200, 26200] millionths. -/

namespace Wang2.Tail.Six

def tile04 : List (ℕ × ℕ × List ℕ) :=
  [(25200, 26200, [32746, 39807, 50400, 64500, 75600, 79700, 88725, 96515, 108200, 125050, 136350, 154200, 157248])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile04_sum :
    (tile04.map (rowCost bound)).sum = 7130570380588028553224953507304206232914487281290420 := by
  decide +kernel

end Wang2.Tail.Six
