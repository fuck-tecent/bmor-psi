import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [26200, 27200] millionths. -/

namespace Wang2.Tail.Six

def tile05 : List (ℕ × ℕ × List ℕ) :=
  [(26200, 27200, [32731, 39262, 52400, 66550, 78600, 88725, 104800, 123050, 129050, 135350, 153450, 157050])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile05_sum :
    (tile05.map (rowCost bound)).sum = 7405801856772767291379866870159407021283404484925180 := by
  decide +kernel

end Wang2.Tail.Six
