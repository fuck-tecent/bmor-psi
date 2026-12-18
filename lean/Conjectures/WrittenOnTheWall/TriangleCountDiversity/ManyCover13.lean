import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs13Many
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.ManyCover

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover13 : covered 13 (table13.map Prod.fst) = true := by decide +kernel

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
