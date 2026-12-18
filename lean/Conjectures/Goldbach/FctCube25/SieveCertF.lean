import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert15 : runBlock ⟨-57,205,187,123,71,41,45,-41,-89,-123,-133,-205,-537⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert16 : runBlock ⟨-64,-32,-32,-32,-16,8,248,64,124,262,374,122,-2353⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert17 : runBlock ⟨-64,0,32,48,48,48,360,36,-36,-216,-486,-945,-2997⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
