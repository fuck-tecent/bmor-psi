import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHarmonic
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderTable

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.TableConfirm
(Goldbach-Proofs, d602db3e9). -/

/- AliasOrderSection1 -/
section

/-! A block of the coprimality test for omitted orders. -/

namespace GBLin.Alias.OrderData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem test1 : sectionTest residual 1 := by
  apply section_of_fast
  decide +kernel

end GBLin.Alias.OrderData

end

/- AliasOrderSection2 -/
section

/-! A block of the coprimality test for omitted orders. -/

namespace GBLin.Alias.OrderData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem test2 : sectionTest residual 2 := by
  apply section_of_fast
  decide +kernel

end GBLin.Alias.OrderData

end

/- AliasOrderSection3 -/
section

/-! A block of the coprimality test for omitted orders. -/

namespace GBLin.Alias.OrderData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem test3 : sectionTest residual 3 := by
  apply section_of_fast
  decide +kernel

end GBLin.Alias.OrderData

end
