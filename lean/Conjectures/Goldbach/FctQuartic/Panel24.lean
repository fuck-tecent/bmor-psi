import Conjectures.Goldbach.FctQuartic.Tile
namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass160 : check 0 0 (5,4) = true := by decide
end Quartic.Tile

namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass161 : check 0 1015 (5,4) = true := by decide
end Quartic.Tile
