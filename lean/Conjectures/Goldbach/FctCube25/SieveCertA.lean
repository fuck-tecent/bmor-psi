import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert0 : runBlock ⟨0,1,0,0,0,0,-144,0,0,0,0,-20736,0⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert1 : runBlock ⟨0,81,0,0,0,0,-144,0,0,0,0,-256,0⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert2 : runBlock ⟨-1,0,0,2,0,0,80,0,0,-640,0,0,-102400⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
