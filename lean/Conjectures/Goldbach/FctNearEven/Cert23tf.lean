import Conjectures.Goldbach.FctNearEven.Core
namespace FctNearEvenCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert23tf : run 2 3 true false (targets 2 3) = true := by decide +kernel
