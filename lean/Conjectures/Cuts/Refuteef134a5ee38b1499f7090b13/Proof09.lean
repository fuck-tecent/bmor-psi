import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Data
namespace Rev23

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem row45 : rowOK 45 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem row46 : rowOK 46 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem cell4x1 : check 4 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem cell4x2 : check 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem cell4x3 : check 4 3 = true := by decide +kernel
end Rev23
