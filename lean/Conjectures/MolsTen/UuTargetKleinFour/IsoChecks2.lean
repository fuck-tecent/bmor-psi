import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen
namespace Iso

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check12 : block 300 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check13 : block 325 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check14 : block 350 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check15 : block 375 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem check16 : block 400 = true := by decide +kernel

end Iso
end KTen
