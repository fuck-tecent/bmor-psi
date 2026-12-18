import Conjectures.ArxivProblems.DittertMaximum.PrimeGap186.StepDotCore

section
namespace Physical186.FaceMatrix
open PrimeGap186 Finset

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem clippedPart01 :
    (clipped 2 (FaceCache.quickSeed FaceCache.rho35419) 87250 89915 =
    1026702369894219973710620273990800715347795408970074976904047324990421766293085052750107) := by
  decide +kernel

end Physical186.FaceMatrix
end
