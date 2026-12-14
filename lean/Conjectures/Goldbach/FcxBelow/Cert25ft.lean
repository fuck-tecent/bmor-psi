import Conjectures.Goldbach.FcxBelow.Core
namespace Fcx
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert25ft : run 2 5 false true (pool 5) = true := by decide +kernel
