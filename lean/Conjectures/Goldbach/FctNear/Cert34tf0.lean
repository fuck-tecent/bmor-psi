import Conjectures.Goldbach.FctNear.Core
namespace FctNearCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert34tf0 : run 3 4 true false ((pool 4).take 2400) = true := by decide +kernel
