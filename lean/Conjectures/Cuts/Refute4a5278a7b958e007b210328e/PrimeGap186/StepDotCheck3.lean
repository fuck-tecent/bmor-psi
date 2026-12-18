import Conjectures.ArxivProblems.DittertMaximum.PrimeGap186.StepDotCore

section
namespace Physical186.FaceMatrix
open PrimeGap186 Finset

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem clippedPart03 :
    (clipped 2 (FaceCache.quickSeed FaceCache.rho44976) 85162 87250 =
    1205332573121046941635998731836788081516180552527893731666745105218572581725824712788737) := by
  decide +kernel

end Physical186.FaceMatrix
end
