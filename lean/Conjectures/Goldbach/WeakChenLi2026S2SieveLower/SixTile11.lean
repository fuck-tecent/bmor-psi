import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [32200, 33200] millionths. -/

namespace Wang2.Tail.Six

def tile11 : List (ℕ × ℕ × List ℕ) :=
  [(32200, 33200, [42275, 47150, 55525, 64400, 72125, 78600, 88725, 96600, 111050, 119750, 129350, 138390, 151950])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile11_sum :
    (tile11.map (rowCost bound)).sum = 3782938495574924528617462946354345538042846959795175 := by
  decide +kernel

end Wang2.Tail.Six
