import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [28200, 29200] millionths. -/

namespace Wang2.Tail.Six

def tile07 : List (ℕ × ℕ × List ℕ) :=
  [(28200, 29200, [35553, 46583, 56400, 66000, 79000, 88725, 100242, 107765, 119050, 125950, 133350, 151950, 155898])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile07_sum :
    (tile07.map (rowCost bound)).sum = 6854024372492537723833741513992681726283938160297496 := by
  decide +kernel

end Wang2.Tail.Six
