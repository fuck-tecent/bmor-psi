import Conjectures.Goldbach.FctQuartic.Sieve

namespace Quartic.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert13 : suite 13 872 569 316 = true := by decide

end Quartic.Check
