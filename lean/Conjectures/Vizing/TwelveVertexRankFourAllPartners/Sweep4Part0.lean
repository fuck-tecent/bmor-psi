import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first4_0_0 : startCheck 4 0 0 19448 0 mid4 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first4_1_0 : startCheck 4 1 0 11440 298 mid4 = true := by
  decide +kernel

end Vizing12
