import Conjectures.ArxivProblems.DittertMaximum.PrimeGap186.StepDotCore

section
namespace Physical186.FaceMatrix
open PrimeGap186 Finset

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem clippedPart02 :
    (clipped 2 (FaceCache.quickSeed FaceCache.rho44781) 84931 87195 =
    1331936224238239854394201142464554567698975080050275881583609465026006602946531036243514) := by
  decide +kernel

end Physical186.FaceMatrix
end
