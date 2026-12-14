import Conjectures.Goldbach.FctNear.Core
namespace FctNearCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert33ft0 : run 3 3 false true ((pool 4).take 2400) = true := by decide +kernel
