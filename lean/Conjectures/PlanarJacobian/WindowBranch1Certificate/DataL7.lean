import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL7p0

namespace B1DataL7
open B1Poly5 B1LayerCommon

def cop7 : ℕ → List Q5
  | 0 => cop7_0
  | 1 => cop7_1
  | 2 => cop7_2
  | _ => []

theorem cop7_ok (i : ℕ) (hi : i < 3) : checkCopRow spec7 (cop7 i) = true := by
  interval_cases i
  · exact okCop7_0
  · exact okCop7_1
  · exact okCop7_2

end B1DataL7
