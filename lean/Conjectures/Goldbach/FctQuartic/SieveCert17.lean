import Conjectures.Goldbach.FctQuartic.Sieve

namespace Quartic.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert17 : suite 17 177 128 69 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert19 : suite 19 102 76 41 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert23 : suite 23 45 36 19 = true := by decide

end Quartic.Check
