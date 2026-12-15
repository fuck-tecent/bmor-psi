import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Numbers
namespace Compressed.Price.Box

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem total : block 120 90 ≤ 32500000000 := by decide +kernel
end Compressed.Price.Box
