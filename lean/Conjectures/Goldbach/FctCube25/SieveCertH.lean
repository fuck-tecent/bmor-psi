import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert21 : runBlock ⟨-81,189,-81,27,-9,9,-207,39,-33,21,-1,-141,359⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert22 : runBlock ⟨100,125,50,15,0,-15,-270,-45,-36,-27,-54,-297,-648⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert23 : runBlock ⟨-125,0,-25,0,15,0,45,0,27,0,-81,0,-729⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
