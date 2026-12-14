import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_4_0 : startCheck 7 11 0 720720 0 mid7 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_5_0 : startCheck 7 15 0 720720 0 mid7 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_6_0 : startCheck 7 19 0 766480 0 mid7 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first7_7_0 : startCheck 7 31 0 720720 0 mid7 = true := by
  decide +kernel

end Vizing12
