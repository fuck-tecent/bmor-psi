import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_17_3 : startCheck 6 519 1637064 545688 6202 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_17_4 : startCheck 6 519 2182752 545688 6592 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_17_5 : startCheck 6 519 2728440 545688 6592 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_17_6 : startCheck 6 519 3274128 545688 7030 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_18_0 : startCheck 6 527 0 511313 7114 mid6 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem first6_18_1 : startCheck 6 527 511313 511313 7189 mid6 = true := by
  decide +kernel

end Vizing12
