import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Banks
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_10 : endCheck 5 2574 445 2119 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_11 : endCheck 5 3019 340 2166 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_12 : endCheck 5 3359 422 2271 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_13 : endCheck 5 3781 333 2367 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_14 : endCheck 5 4114 277 2454 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_15 : endCheck 5 4391 189 2571 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_16 : endCheck 5 4580 229 2798 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_17 : endCheck 5 4809 202 3008 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_18 : endCheck 5 5011 170 3219 mid5 (bank 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem rear5_19 : endCheck 5 5181 163 3583 mid5 (bank 5) = true := by
  decide +kernel

end Vizing12
