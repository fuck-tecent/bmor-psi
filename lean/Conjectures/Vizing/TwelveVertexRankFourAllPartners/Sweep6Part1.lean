import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_0_5 : startCheck 6 0 2974573 594915 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_0_6 : startCheck 6 0 3569488 594914 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_0_7 : startCheck 6 0 4164402 594915 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_0_8 : startCheck 6 0 4759317 594915 0 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_0_9 : startCheck 6 0 5354232 594915 0 mid6 = true := by
  decide +kernel

end Vizing12
