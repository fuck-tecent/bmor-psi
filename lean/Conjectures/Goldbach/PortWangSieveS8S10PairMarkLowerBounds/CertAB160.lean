import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridRows

namespace PM.Grid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem ab_block_160 : rows ab 160 16 = 76158188173 := by
  decide +kernel

end PM.Grid
