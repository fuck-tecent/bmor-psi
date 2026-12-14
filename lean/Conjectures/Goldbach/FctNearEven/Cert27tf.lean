import Conjectures.Goldbach.FctNearEven.Core
namespace FctNearEvenCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert27tf : run 2 7 true false (targets 2 7) = true := by decide +kernel
