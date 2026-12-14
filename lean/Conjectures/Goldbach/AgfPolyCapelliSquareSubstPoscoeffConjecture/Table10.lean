import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Three

/-! Degree 10. The entries give low-bit translations for each high word. -/

namespace CapelliSplit.Low

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private def shifts10 : List ℕ := [
  0x40402100380a040d0341a1d120045e2e090342c0901014102a008280439060140404
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem checked10 : tripleCheck 10 9 shifts10 = true := by decide +kernel

end CapelliSplit.Low
