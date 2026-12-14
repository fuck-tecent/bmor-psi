import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_27_1 : startCheck 6 16435 529690 529690 47298 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_27_2 : startCheck 6 16435 1059380 529690 53723 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_27_3 : startCheck 6 16435 1589070 529690 56737 mid6 = true := by
  decide +kernel

end Vizing12
