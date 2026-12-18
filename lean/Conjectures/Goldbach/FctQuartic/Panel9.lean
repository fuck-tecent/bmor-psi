import Conjectures.Goldbach.FctQuartic.Tile
namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass060 : check 0 0 (2,2) = true := by decide
end Quartic.Tile

namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass061 : check 0 1015 (2,2) = true := by decide
end Quartic.Tile
