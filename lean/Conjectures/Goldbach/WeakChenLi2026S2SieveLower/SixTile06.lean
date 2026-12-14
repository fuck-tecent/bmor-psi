import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [27200, 28200] millionths. -/

namespace Wang2.Tail.Six

def tile06 : List (ℕ × ℕ × List ℕ) :=
  [(27200, 28200, [35683, 44166, 54400, 65000, 74625, 79600, 88725, 98300, 105800, 121050, 129000, 134350, 152700, 156348])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile06_sum :
    (tile06.map (rowCost bound)).sum = 6599994043908944605964185649630419920515603028103098 := by
  decide +kernel

end Wang2.Tail.Six
