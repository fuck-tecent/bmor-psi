import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_25_2 : startCheck 6 16403 1147874 573937 36990 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_25_3 : startCheck 6 16403 1721811 573937 40113 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_25_4 : startCheck 6 16403 2295748 573937 41145 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_26_0 : startCheck 6 16417 0 572764 41691 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_26_1 : startCheck 6 16417 572764 572765 42138 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_26_2 : startCheck 6 16417 1145529 572764 42820 mid6 = true := by
  decide +kernel

end Vizing12
