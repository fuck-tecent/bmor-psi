import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert6 : runBlock ⟨3,1,-2,0,-4,-4,24,16,-80,-48,-928,-2176,27072⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert7 : runBlock ⟨6,31,-32,24,-16,8,-144,64,-128,192,-256,-256,3072⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert8 : runBlock ⟨6,37,36,27,18,9,-144,-81,-162,-243,-324,-1053,-4374⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
