import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row8Part0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row8Part1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row8Part2
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderFiveHalves.Row8
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem cost : checkPalmQuote (RankData.ofRow 3 8) (group (binaryFace 3)) x = true := by
  exact finishCosts (joinCosts sub0 (joinCosts sub1 sub2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 3 8 / Imin ≤ (12009121688668 : ℝ) / 10^18 := by
  refine palm_inner_coarse (xs := [x]) (limit := 12009121688668) setup (by decide) (by decide +kernel) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186BaseOrderFiveHalves.Row8
