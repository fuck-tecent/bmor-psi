import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_0 : rows tightAC 0 16 = 140502562156 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_16 : rows tightAC 16 16 = 123598201135 := by decide +kernel
end PM.Grid
