import Conjectures.Goldbach.FctCube25.SieveProof

namespace CubeTwentyFive.Sieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert18 : runBlock ⟨-64,32,-32,32,-16,-8,248,-64,124,-262,374,-122,-2353⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert19 : runBlock ⟨-64,64,-32,16,-16,32,-424,76,-68,28,134,-859,2207⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem cert20 : runBlock ⟨-81,27,-27,27,-9,-9,171,-33,63,-141,149,67,-1657⟩ = true := by decide +kernel

end CubeTwentyFive.Sieve
