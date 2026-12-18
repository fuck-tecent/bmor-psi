import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert3 : runBlock ⟨-1,0,-1,0,3,0,45,0,135,0,-2025,0,-91125⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert4 : runBlock ⟨-1,1,1,1,-1,5,-25,-35,-65,-215,1025,-7975,-57025⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert5 : runBlock ⟨1,0,-1,0,-3,0,45,0,-135,0,-2025,0,91125⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
