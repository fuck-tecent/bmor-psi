import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Three

/-! Degree 12. The entries give low-bit translations for each high word. -/

namespace CapelliSplit.Low

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private def shifts12 : List ℕ := [
  0x81e0b62680f01805c0d45e0560e20341b01b03e250028420660d05200b0500f4120b11720b007010
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem checked12 : tripleCheck 12 11 shifts12 = true := by decide +kernel

end CapelliSplit.Low
