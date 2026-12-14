import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [33200, 34200] millionths. -/

namespace Wang2.Tail.Six

def tile12 : List (ℕ × ℕ × List ℕ) :=
  [(33200, 34200, [45300, 54525, 66400, 71625, 78465, 88725, 99600, 109050, 118200, 128350, 148420, 153800])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile12_sum :
    (tile12.map (rowCost bound)).sum = 3798156644795369541680281035651568712735913498110760 := by
  decide +kernel

end Wang2.Tail.Six
