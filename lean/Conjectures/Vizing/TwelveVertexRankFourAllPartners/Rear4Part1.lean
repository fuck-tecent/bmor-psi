import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_10 : endCheck 4 247 19 923 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_11 : endCheck 4 266 21 1006 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_12 : endCheck 4 287 22 1239 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_13 : endCheck 4 309 22 1324 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_14 : endCheck 4 331 18 1460 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_15 : endCheck 4 349 19 1759 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_16 : endCheck 4 368 13 2068 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_17 : endCheck 4 381 15 2315 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_18 : endCheck 4 396 15 2614 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_19 : endCheck 4 411 20 2719 mid4 (bank 4) = true := by
  decide +kernel

end Vizing12
