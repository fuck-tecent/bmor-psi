import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [30200, 31200] millionths. -/

namespace Wang2.Tail.Six

def tile09 : List (ℕ × ℕ × List ℕ) :=
  [(30200, 31200, [37170, 47950, 57525, 60400, 73125, 79365, 88725, 97200, 115050, 122850, 131350, 150270, 155000])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile09_sum :
    (tile09.map (rowCost bound)).sum = 5626321812901001228497308964423038466744611874286004 := by
  decide +kernel

end Wang2.Tail.Six
