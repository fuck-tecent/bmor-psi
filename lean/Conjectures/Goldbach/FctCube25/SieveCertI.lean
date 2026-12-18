import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert24 : runBlock ⟨125,0,-25,0,-15,0,45,0,-27,0,-81,0,729⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert25 : runBlock ⟨-162,-27,0,27,18,9,108,15,6,-51,-88,-93,-710⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert26 : runBlock ⟨-185,-12,31,44,27,20,157,12,-17,-76,-105,-148,-701⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
