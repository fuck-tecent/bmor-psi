import Conjectures.Goldbach.FctQuartic.Sieve

namespace Quartic.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert97 : suite 97 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert101 : suite 101 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert103 : suite 103 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert107 : suite 107 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert109 : suite 109 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert113 : suite 113 2 2 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem cert127 : suite 127 2 1 0 = true := by decide

end Quartic.Check
