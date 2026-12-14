import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_20 : endCheck 4 431 20 2916 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_21 : endCheck 4 451 14 3137 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_22 : endCheck 4 465 55 3337 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_23 : endCheck 4 520 25 3429 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_24 : endCheck 4 545 24 3471 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_25 : endCheck 4 569 8 3671 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_26 : endCheck 4 577 11 3908 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_27 : endCheck 4 588 11 4492 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_28 : endCheck 4 599 9 4655 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_29 : endCheck 4 608 20 4827 mid4 (bank 4) = true := by
  decide +kernel

end Vizing12
