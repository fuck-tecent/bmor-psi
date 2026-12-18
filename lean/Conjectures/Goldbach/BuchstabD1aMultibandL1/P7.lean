import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_96 : rows tightAC 96 16 = 64916073927 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAC_112 : rows tightAC 112 16 = 56159412727 := by decide +kernel
end PM.Grid
