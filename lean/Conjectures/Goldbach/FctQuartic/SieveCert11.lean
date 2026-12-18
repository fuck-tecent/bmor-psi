import Conjectures.Goldbach.FctQuartic.Sieve

namespace Quartic.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert11 : suite 11 2989 1805 1024 = true := by decide

end Quartic.Check
