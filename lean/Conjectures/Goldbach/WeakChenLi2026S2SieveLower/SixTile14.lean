import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [35200, 36700] millionths. -/

namespace Wang2.Tail.Six

def tile14 : List (ℕ × ℕ × List ℕ) :=
  [(35200, 36700, [43100, 52025, 61600, 70375, 75150, 79900, 88725, 104050, 113380, 119600, 125850, 138360, 146700, 153900])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile14_sum :
    (tile14.map (rowCost bound)).sum = 3152657225331014193574903036985100003778840393424100 := by
  decide +kernel

end Wang2.Tail.Six
