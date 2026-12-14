import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_0_0 : startCheck 7 0 0 766480 0 mid7 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_1_0 : startCheck 7 1 0 766480 0 mid7 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_2_0 : startCheck 7 3 0 766480 0 mid7 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_3_0 : startCheck 7 7 0 766480 0 mid7 = true := by
  decide +kernel

end Vizing12
