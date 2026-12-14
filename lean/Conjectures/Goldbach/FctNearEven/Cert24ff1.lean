import Conjectures.Goldbach.FctNearEven.Core
namespace FctNearEvenCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert24ff1 : run 2 4 false false (((pool 4).drop 2400).take 2400) = true := by decide +kernel
