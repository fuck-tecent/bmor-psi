import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_64 : rows tightAA 64 16 = 152822801167 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_80 : rows tightAA 80 16 = 97900622679 := by decide +kernel
end PM.Grid
