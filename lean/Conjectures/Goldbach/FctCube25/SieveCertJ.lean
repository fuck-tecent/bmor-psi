import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert27 : runBlock ⟨192,32,-32,0,-16,-8,24,8,-20,-6,-58,-68,423⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert28 : runBlock ⟨295,17,-55,25,-25,5,31,5,-25,25,-55,17,295⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert29 : runBlock ⟨359,141,-1,-21,-33,-39,-207,-9,-9,-27,-81,-189,-81⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
