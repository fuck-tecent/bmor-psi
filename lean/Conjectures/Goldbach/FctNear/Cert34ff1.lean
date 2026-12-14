import Conjectures.Goldbach.FctNear.Core
namespace FctNearCheck
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert34ff1 : run 3 4 false false (((pool 4).drop 2400).take 2400) = true := by decide +kernel
