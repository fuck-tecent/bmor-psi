import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12Part0
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12Part1
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12Part2
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row12
noncomputable section
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem cost : checkPalmQuote (RankData.ofRow 5 12) (group (binaryFace 5)) x = true := by
  exact finishCosts (joinCosts sub0 (joinCosts sub1 sub2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 5 12 / Imin ≤ (11632061739670 : ℝ) / 10^18 := by
  refine palm_inner_coarse (xs := [x]) (limit := 11632061739670) setup (by decide) (by decide +kernel) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186EnlargedOrderFiveHalves.Row12
