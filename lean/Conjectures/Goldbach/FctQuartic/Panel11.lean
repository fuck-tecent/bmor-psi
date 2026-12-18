import Conjectures.Goldbach.FctQuartic.Tile
namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass071 : check 0 1015 (2,3) = true := by decide
end Quartic.Tile

namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass072 : check 209 0 (2,3) = true := by decide
end Quartic.Tile
