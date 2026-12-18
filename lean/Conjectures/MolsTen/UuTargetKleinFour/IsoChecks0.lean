import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen
namespace Iso

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check00 : block 0 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check01 : block 25 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check02 : block 50 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check03 : block 75 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check04 : block 100 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check05 : block 125 = true := by decide +kernel

end Iso
end KTen
