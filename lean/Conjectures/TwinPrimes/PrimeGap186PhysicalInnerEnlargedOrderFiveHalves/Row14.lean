import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row14Part0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row14Part1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row14Part2
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row14
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem cost : checkPalmQuote (RankData.ofRow 5 14) (group (binaryFace 5)) x = true := by
  exact finishCosts (joinCosts sub0 (joinCosts sub1 sub2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 5 14 / Imin ≤ (6136054632765 : ℝ) / 10^18 := by
  refine palm_inner_coarse (xs := [x]) (limit := 6136054632765) setup (by decide) (by decide +kernel) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186EnlargedOrderFiveHalves.Row14
