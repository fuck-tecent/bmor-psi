import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridRows

namespace PM.Grid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem ab_block_16 : rows ab 16 16 = 113865882000 := by
  decide +kernel

end PM.Grid
