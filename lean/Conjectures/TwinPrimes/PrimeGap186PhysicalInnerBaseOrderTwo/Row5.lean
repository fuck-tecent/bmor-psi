import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5Part0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5Part1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5Part2
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderTwo.Row5
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem cost : checkPalmQuote (RankData.ofRow 2 5) (group (binaryFace 2)) x = true := by
  exact finishCosts (joinCosts sub0 (joinCosts sub1 sub2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 2 5 / Imin ≤ (4871216699917 : ℝ) / 10^18 := by
  refine palm_inner_coarse (xs := [x]) (limit := 4871216699917) setup (by decide) (by decide +kernel) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186BaseOrderTwo.Row5
