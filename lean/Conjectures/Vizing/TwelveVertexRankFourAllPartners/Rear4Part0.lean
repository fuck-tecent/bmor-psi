import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_0 : endCheck 4 0 20 0 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_1 : endCheck 4 20 21 72 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_2 : endCheck 4 41 20 247 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_3 : endCheck 4 61 52 402 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_4 : endCheck 4 113 15 413 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_5 : endCheck 4 128 23 477 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_6 : endCheck 4 151 25 574 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_7 : endCheck 4 176 20 644 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_8 : endCheck 4 196 22 721 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_9 : endCheck 4 218 29 819 mid4 (bank 4) = true := by
  decide +kernel

end Vizing12
