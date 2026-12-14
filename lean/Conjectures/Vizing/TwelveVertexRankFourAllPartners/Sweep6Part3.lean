import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_1_6 : startCheck 6 1 3276907 546151 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_1_7 : startCheck 6 1 3823058 546151 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_1_8 : startCheck 6 1 4369209 546151 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_1_9 : startCheck 6 1 4915360 546152 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_2_0 : startCheck 6 3 0 598158 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_2_1 : startCheck 6 3 598158 598158 0 mid6 = true := by
  decide +kernel

end Vizing12
