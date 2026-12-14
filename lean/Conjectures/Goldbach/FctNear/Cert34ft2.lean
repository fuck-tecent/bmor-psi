import Conjectures.Goldbach.FctNear.Core
namespace FctNearCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert34ft2 : run 3 4 false true (((pool 4).drop 2400).drop 2400) = true := by decide +kernel
