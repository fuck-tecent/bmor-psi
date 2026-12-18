import Conjectures.ArxivProblems.DittertMaximum.PrimeGap186.StepDotCore

section
namespace Physical186.FaceMatrix
open PrimeGap186 Finset

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem clippedPart00 :
    (clipped 2 (FaceCache.quickSeed FaceCache.rho35265) 87195 89525 =
    934545883098269981594072954707280723804300726756219141627815680717400657305816060860311) := by
  decide +kernel

end Physical186.FaceMatrix
end
