import Conjectures.WrittenOnTheWall.TriangleCountDiversity.Certs9Many
import Conjectures.WrittenOnTheWall.TriangleCountDiversity.ManyCover

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover9 : covered 9 (table9.map Prod.fst) = true := by decide +kernel

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
