import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [36700, 38200] millionths. -/

namespace Wang2.Tail.Six

def tile15 : List (ℕ × ℕ × List ℕ) :=
  [(36700, 38200, [42425, 50525, 59800, 69625, 73400, 79000, 88725, 101050, 110100, 115800, 124350, 141180, 152400])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile15_sum :
    (tile15.map (rowCost bound)).sum = 2175773449894736983230353855788833980891759757154170 := by
  decide +kernel

end Wang2.Tail.Six
