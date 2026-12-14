import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL3p0
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL3p1
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL3p2

namespace B1DataL3
open B1Poly5 B1LayerCommon

def prow3 : ℕ → List Q5
  | 0 => prow3_0
  | 1 => prow3_1
  | 2 => prow3_2
  | 3 => prow3_3
  | 4 => prow3_4
  | 5 => prow3_5
  | 6 => prow3_6
  | 7 => prow3_7
  | 8 => prow3_8
  | 9 => prow3_9
  | 10 => prow3_10
  | 11 => prow3_11
  | 12 => prow3_12
  | 13 => prow3_13
  | 14 => prow3_14
  | 15 => prow3_15
  | 16 => prow3_16
  | 19 => prow3_19
  | _ => []

def fcs3 : ℕ → List (ℕ × Q5)
  | 0 => fcs3_0
  | 1 => fcs3_1
  | 2 => fcs3_2
  | 3 => fcs3_3
  | 4 => fcs3_4
  | 5 => fcs3_5
  | 6 => fcs3_6
  | 7 => fcs3_7
  | 8 => fcs3_8
  | 9 => fcs3_9
  | 10 => fcs3_10
  | 11 => fcs3_11
  | 12 => fcs3_12
  | 13 => fcs3_13
  | 14 => fcs3_14
  | 15 => fcs3_15
  | 16 => fcs3_16
  | 19 => fcs3_19
  | _ => []

theorem pop3_ok (pc : ℕ) (hpc : pc < spec3.nv) (hnf : pc ∉ [17, 18]) :
    checkPopRow spec3 (prow3 pc) pc dL3 (fcs3 pc) = true := by
  have hlt : pc < 20 := hpc
  interval_cases pc
  · exact ok3_0
  · exact ok3_1
  · exact ok3_2
  · exact ok3_3
  · exact ok3_4
  · exact ok3_5
  · exact ok3_6
  · exact ok3_7
  · exact ok3_8
  · exact ok3_9
  · exact ok3_10
  · exact ok3_11
  · exact ok3_12
  · exact ok3_13
  · exact ok3_14
  · exact ok3_15
  · exact ok3_16
  · simp at hnf
  · simp at hnf
  · exact ok3_19

end B1DataL3
