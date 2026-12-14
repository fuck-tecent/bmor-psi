import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [38200, 42700] millionths. -/

namespace Wang2.Tail.Six

def tile16 : List (ℕ × ℕ × List ℕ) :=
  [(38200, 39700, [41900, 49025, 58900, 68875, 76400, 83420, 98050, 112930, 122850, 131690, 148650]),
   (39700, 41200, [47525, 58000, 68125, 77850, 88170, 95050, 103837, 112625, 121350, 143320]),
   (41200, 42700, [46025, 57100, 67375, 76500, 88725, 92050, 103900, 111800, 119850, 142200])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile16_sum :
    (tile16.map (rowCost bound)).sum = 5093442012452782002184523024680065911147656461877686 := by
  decide +kernel

end Wang2.Tail.Six
