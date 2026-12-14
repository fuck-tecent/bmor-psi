import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_20 : endCheck 5 5344 202 4051 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_21 : endCheck 5 5546 269 4559 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_22 : endCheck 5 5815 152 4717 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_23 : endCheck 5 5967 238 5068 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_24 : endCheck 5 6205 260 5514 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_25 : endCheck 5 6465 198 5726 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_26 : endCheck 5 6663 273 6111 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_27 : endCheck 5 6936 298 6409 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_28 : endCheck 5 7234 288 6497 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_29 : endCheck 5 7522 304 6782 mid5 (bank 5) = true := by
  decide +kernel

end Vizing12
