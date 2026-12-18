import Conjectures.Goldbach.FctQuartic.Sieve

namespace Quartic.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert53 : suite 53 5 4 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert59 : suite 59 4 4 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert61 : suite 61 4 3 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert67 : suite 67 3 3 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert71 : suite 71 3 3 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert73 : suite 73 3 3 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert79 : suite 79 3 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert83 : suite 83 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert89 : suite 89 2 2 1 = true := by decide

end Quartic.Check
