import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_0 : rows tightAA 0 16 = 524835060302 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_16 : rows tightAA 16 16 = 401197692525 := by decide +kernel
end PM.Grid
