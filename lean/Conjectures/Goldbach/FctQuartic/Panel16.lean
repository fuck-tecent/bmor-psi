import Conjectures.Goldbach.FctQuartic.Tile
namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass102 : check 209 0 (3,1) = true := by decide
end Quartic.Tile

namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass110 : check 0 0 (3,3) = true := by decide
end Quartic.Tile
