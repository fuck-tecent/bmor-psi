import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_60 : endCheck 4 997 10 14521 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_61 : endCheck 4 1007 11 15087 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_62 : endCheck 4 1018 11 15477 mid4 (bank 4) = true := by
  decide +kernel

end Vizing12
