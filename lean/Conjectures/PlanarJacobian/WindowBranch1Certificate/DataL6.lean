import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL6p0
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL6p1
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL6p2

namespace B1DataL6
open B1Poly5 B1LayerCommon

def prow6 : ℕ → List Q5
  | 0 => prow6_0
  | 1 => prow6_1
  | 2 => prow6_2
  | 3 => prow6_3
  | 4 => prow6_4
  | 5 => prow6_5
  | 6 => prow6_6
  | 7 => prow6_7
  | 8 => prow6_8
  | 9 => prow6_9
  | 10 => prow6_10
  | 11 => prow6_11
  | 12 => prow6_12
  | 13 => prow6_13
  | 14 => prow6_14
  | _ => []

def fcs6 : ℕ → List (ℕ × Q5)
  | 0 => fcs6_0
  | 1 => fcs6_1
  | 2 => fcs6_2
  | 3 => fcs6_3
  | 4 => fcs6_4
  | 5 => fcs6_5
  | 6 => fcs6_6
  | 7 => fcs6_7
  | 8 => fcs6_8
  | 9 => fcs6_9
  | 10 => fcs6_10
  | 11 => fcs6_11
  | 12 => fcs6_12
  | 13 => fcs6_13
  | 14 => fcs6_14
  | _ => []

theorem pop6_ok (pc : ℕ) (hpc : pc < spec6.nv) (hnf : pc ∉ []) :
    checkPopRow spec6 (prow6 pc) pc dL6 (fcs6 pc) = true := by
  have hlt : pc < 15 := hpc
  interval_cases pc
  · exact ok6_0
  · exact ok6_1
  · exact ok6_2
  · exact ok6_3
  · exact ok6_4
  · exact ok6_5
  · exact ok6_6
  · exact ok6_7
  · exact ok6_8
  · exact ok6_9
  · exact ok6_10
  · exact ok6_11
  · exact ok6_12
  · exact ok6_13
  · exact ok6_14

def cop6 : ℕ → List Q5
  | 0 => cop6_0
  | 1 => cop6_1
  | _ => []

theorem cop6_ok (i : ℕ) (hi : i < 2) : checkCopRow spec6 (cop6 i) = true := by
  interval_cases i
  · exact okCop6_0
  · exact okCop6_1

end B1DataL6
