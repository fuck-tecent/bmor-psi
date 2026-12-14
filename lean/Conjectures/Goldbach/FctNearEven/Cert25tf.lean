import Conjectures.Goldbach.FctNearEven.Core
namespace FctNearEvenCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert25tf : run 2 5 true false (targets 2 5) = true := by decide +kernel
