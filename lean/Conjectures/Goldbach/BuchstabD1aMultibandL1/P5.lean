import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_32 : rows tightAC 32 16 = 108708700870 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_48 : rows tightAC 48 16 = 95405943416 := by decide +kernel
end PM.Grid
