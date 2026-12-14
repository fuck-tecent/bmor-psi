import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [23200, 25200] millionths. -/

namespace Wang2.Tail.Six

def tile03 : List (ℕ × ℕ × List ℕ) :=
  [(23200, 24200, [34383, 46400, 59570, 69600, 79200, 88725, 103770, 113882, 129050, 142157, 156900]),
   (24200, 25200, [39437, 48400, 63525, 72600, 79050, 88725, 96800, 111800, 127050, 138770, 156350])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile03_sum :
    (tile03.map (rowCost bound)).sum = 14221127452552953749674452573288653432822847795586510 := by
  decide +kernel

end Wang2.Tail.Six
