import Conjectures.Goldbach.FctNearEven.Core
namespace FctNearEvenCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert33tf : run 3 3 true false (targets 3 3) = true := by decide +kernel
