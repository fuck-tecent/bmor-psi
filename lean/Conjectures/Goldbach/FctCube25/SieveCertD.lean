import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert9 : runBlock ⟨-7,22,-13,6,-3,6,-207,54,-63,54,27,-1242,4293⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert10 : runBlock ⟨-10,1,4,7,2,5,80,-5,-50,-215,-100,-625,-10150⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert11 : runBlock ⟨-19,-5,-8,-2,8,8,80,16,64,64,-256,-640,-5632⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
