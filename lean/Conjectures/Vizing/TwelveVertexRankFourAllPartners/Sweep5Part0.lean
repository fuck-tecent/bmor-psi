import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_0_0 : startCheck 5 0 0 368140 0 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_0_1 : startCheck 5 0 368140 368141 40 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_1_0 : startCheck 5 1 0 593775 67 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_2_0 : startCheck 5 3 0 296010 523 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_3_0 : startCheck 5 7 0 296010 1374 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_4_0 : startCheck 5 19 0 134596 2515 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_5_0 : startCheck 5 33 0 475020 6743 mid5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first5_6_0 : startCheck 5 51 0 54264 12050 mid5 = true := by
  decide +kernel

end Vizing12
