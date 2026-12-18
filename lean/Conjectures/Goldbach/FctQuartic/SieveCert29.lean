import Conjectures.Goldbach.FctQuartic.Sieve

namespace Quartic.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert29 : suite 29 20 17 9 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert31 : suite 31 17 14 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert37 : suite 37 10 9 4 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert41 : suite 41 8 7 3 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert43 : suite 43 7 6 3 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert47 : suite 47 6 5 2 = true := by decide

end Quartic.Check
