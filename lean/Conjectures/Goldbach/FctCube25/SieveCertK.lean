import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert30 : runBlock ⟨-395,-153,-92,-26,24,40,304,48,64,64,0,-128,-512⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert31 : runBlock ⟨-512,-128,0,64,64,48,304,40,24,-26,-92,-153,-395⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert32 : runBlock ⟨-537,205,-133,123,-89,41,45,-41,71,-123,187,-205,-57⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
