import Conjectures.Goldbach.FctNear.Core
namespace FctNearCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert35tf : run 3 5 true false (pool 5) = true := by decide +kernel
