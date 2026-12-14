import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [31200, 32200] millionths. -/

namespace Wang2.Tail.Six

def tile10 : List (ℕ × ℕ × List ℕ) :=
  [(31200, 32200, [39000, 46800, 56160, 62400, 72625, 79065, 88725, 93600, 101380, 113050, 121300, 130350, 146983, 154600])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile10_sum :
    (tile10.map (rowCost bound)).sum = 4329940395899508762808721847614239694719035919780427 := by
  decide +kernel

end Wang2.Tail.Six
