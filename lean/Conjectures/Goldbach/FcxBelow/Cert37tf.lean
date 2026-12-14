import Conjectures.Goldbach.FcxBelow.Core
namespace Fcx
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem Cert37tf : run 3 7 true false (pool 7) = true := by decide +kernel
