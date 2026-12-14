import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [34200, 35200] millionths. -/

namespace Wang2.Tail.Six

def tile13 : List (ℕ × ℕ × List ℕ) :=
  [(34200, 35200, [43350, 53525, 61300, 68400, 74910, 79250, 88725, 99720, 107050, 116650, 127350, 145283, 153400])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile13_sum :
    (tile13.map (rowCost bound)).sum = 2882156094375337122658413083640226611275492748227120 := by
  decide +kernel

end Wang2.Tail.Six
