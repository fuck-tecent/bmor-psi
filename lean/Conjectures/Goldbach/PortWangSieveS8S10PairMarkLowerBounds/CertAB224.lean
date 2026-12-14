import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridRows

namespace PM.Grid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem ab_block_224 : rows ab 224 16 = 64360338538 := by
  decide +kernel

end PM.Grid
