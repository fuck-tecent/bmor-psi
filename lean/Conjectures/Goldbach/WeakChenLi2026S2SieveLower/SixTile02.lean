import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [21700, 23200] millionths. -/

namespace Wang2.Tail.Six

def tile02 : List (ℕ × ℕ × List ℕ) :=
  [(21700, 22450, [30380, 43400, 52080, 65100, 79988, 88725, 105030, 116350, 132550, 147655, 157725]),
   (22450, 23200, [30316, 42117, 52033, 67350, 79838, 88725, 104040, 115300, 131050, 141135, 156263])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile02_sum :
    (tile02.map (rowCost bound)).sum = 8112579855001373417321714271263818533879887000185028 := by
  decide +kernel

end Wang2.Tail.Six
