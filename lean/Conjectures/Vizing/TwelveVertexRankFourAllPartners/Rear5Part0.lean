import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_0 : endCheck 5 0 526 0 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_1 : endCheck 5 526 266 23 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_2 : endCheck 5 792 338 242 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_3 : endCheck 5 1130 254 312 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_4 : endCheck 5 1384 234 472 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_5 : endCheck 5 1618 216 754 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_6 : endCheck 5 1834 201 964 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_7 : endCheck 5 2035 176 1110 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_8 : endCheck 5 2211 177 1351 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_9 : endCheck 5 2388 186 1817 mid5 (bank 5) = true := by
  decide +kernel

end Vizing12
