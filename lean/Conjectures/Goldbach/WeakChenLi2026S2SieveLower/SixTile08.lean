import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [29200, 30200] millionths. -/

namespace Wang2.Tail.Six

def tile08 : List (ℕ × ℕ × List ℕ) :=
  [(29200, 30200, [37880, 49100, 58400, 64490, 73625, 79500, 88725, 96210, 101800, 116800, 124400, 132350, 145100, 153600])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile08_sum :
    (tile08.map (rowCost bound)).sum = 5781220729677141519285005510284942304881720893059795 := by
  decide +kernel

end Wang2.Tail.Six
