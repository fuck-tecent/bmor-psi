import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan

/-! The least label in [53700, 72510] millionths. -/

namespace Wang2.Tail.Six

def tile18 : List (ℕ × ℕ × List ℕ) :=
  [(53700, 55700, [66050, 76450, 88725, 95975, 106850, 117844]),
   (55700, 57700, [62050, 71725, 78175, 88725, 104850, 115942, 132582]),
   (57700, 59700, [58875, 68963, 76867, 88725, 102850, 115400, 129825]),
   (59700, 61700, [68115, 73725, 77975, 88725, 100850, 113044]),
   (61700, 63700, [71200, 78210, 88725, 98850, 111444]),
   (63700, 66700, [70420, 78045, 88725, 95850, 125325]),
   (66700, 69700, [77625, 88725, 113090]),
   (69700, 72510, [77310, 88725])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem tile18_sum :
    (tile18.map (rowCost bound)).sum = 1296481975844580686624642843266335668844502064712778 := by
  decide +kernel

end Wang2.Tail.Six
