import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_0 : endCheck 6 0 2449 0 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_1 : endCheck 6 2449 2077 146 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_2 : endCheck 6 4526 2093 274 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_3 : endCheck 6 6619 2091 434 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_4 : endCheck 6 8710 1962 610 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_5 : endCheck 6 10672 1819 695 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_6 : endCheck 6 12491 1673 855 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_7 : endCheck 6 14164 1835 1130 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_8 : endCheck 6 15999 1945 1333 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_9 : endCheck 6 17944 1680 1637 mid6 (bank 6) = true := by
  decide +kernel

end Vizing12
