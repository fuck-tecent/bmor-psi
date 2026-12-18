import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert12 : runBlock ⟨-25,0,0,10,0,0,80,0,0,-128,0,0,-4096⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert13 : runBlock ⟨-25,50,-25,10,-5,10,-235,50,-49,34,31,-614,1763⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert14 : runBlock ⟨55,29,-7,-3,-9,-15,-81,9,-9,-27,-135,-459,567⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
