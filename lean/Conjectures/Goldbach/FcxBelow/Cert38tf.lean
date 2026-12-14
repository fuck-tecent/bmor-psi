import Conjectures.Goldbach.FcxBelow.Core
namespace Fcx
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert38tf : run 3 8 true false (pool 8) = true := by decide +kernel
