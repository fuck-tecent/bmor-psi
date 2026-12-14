import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridRows

namespace PM.Grid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem ac_block_0 : rows ac 0 32 = 730514585379 := by
  decide +kernel

end PM.Grid
