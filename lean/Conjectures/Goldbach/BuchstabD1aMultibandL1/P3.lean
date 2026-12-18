import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_96 : rows tightAA 96 16 = 52623085749 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_112 : rows tightAA 112 16 = 15696160238 := by decide +kernel
end PM.Grid
