import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_10 : endCheck 6 19624 1651 1919 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_11 : endCheck 6 21275 1663 2276 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_12 : endCheck 6 22938 1676 2610 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_13 : endCheck 6 24614 2092 3004 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_14 : endCheck 6 26706 1983 3283 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_15 : endCheck 6 28689 1939 3597 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_16 : endCheck 6 30628 2419 3990 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_17 : endCheck 6 33047 2313 4114 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_18 : endCheck 6 35360 2256 4261 mid6 (bank 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear6_19 : endCheck 6 37616 2080 4436 mid6 (bank 6) = true := by
  decide +kernel

end Vizing12
