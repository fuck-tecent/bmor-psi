import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_50 : endCheck 4 897 8 10748 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_51 : endCheck 4 905 5 11038 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_52 : endCheck 4 910 14 11541 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_53 : endCheck 4 924 6 11983 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_54 : endCheck 4 930 14 12540 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_55 : endCheck 4 944 16 13019 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_56 : endCheck 4 960 8 13642 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_57 : endCheck 4 968 11 13793 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_58 : endCheck 4 979 7 14056 mid4 (bank 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear4_59 : endCheck 4 986 11 14360 mid4 (bank 4) = true := by
  decide +kernel

end Vizing12
