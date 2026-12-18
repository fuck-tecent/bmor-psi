import Conjectures.Goldbach.BuchstabD1aMultibandL1.PDefs
namespace PM.Grid
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_32 : rows tightAA 32 16 = 301217816808 := by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem tightAA_48 : rows tightAA 48 16 = 219614125560 := by decide +kernel
end PM.Grid
