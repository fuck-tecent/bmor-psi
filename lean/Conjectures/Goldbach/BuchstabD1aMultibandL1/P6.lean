import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_64 : rows tightAC 64 16 = 83422093627 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_80 : rows tightAC 80 16 = 73427167485 := by decide +kernel
end PM.Grid
