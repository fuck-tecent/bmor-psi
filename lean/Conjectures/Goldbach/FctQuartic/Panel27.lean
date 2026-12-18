import Conjectures.Goldbach.FctQuartic.Tile
namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass180 : check 0 0 (6,1) = true := by decide
end Quartic.Tile

namespace Quartic.Tile
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem pass181 : check 0 1015 (6,1) = true := by decide
end Quartic.Tile
