import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs15Many
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.ManyCover

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover15 : covered 15 (table15.map Prod.fst) = true := by decide +kernel

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
