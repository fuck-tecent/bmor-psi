import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridRows

namespace PM.Grid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem ab_block_128 : rows ab 128 16 = 82884234465 := by
  decide +kernel

end PM.Grid
