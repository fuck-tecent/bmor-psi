import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL4p0
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL4p1
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL4p2

namespace B1DataL4
open B1Poly5 B1LayerCommon

def prow4 : ℕ → List Q5
  | 0 => prow4_0
  | 1 => prow4_1
  | 2 => prow4_2
  | 3 => prow4_3
  | 4 => prow4_4
  | 5 => prow4_5
  | 6 => prow4_6
  | 7 => prow4_7
  | 8 => prow4_8
  | 9 => prow4_9
  | 10 => prow4_10
  | 11 => prow4_11
  | 12 => prow4_12
  | 13 => prow4_13
  | 14 => prow4_14
  | 15 => prow4_15
  | 16 => prow4_16
  | 18 => prow4_18
  | _ => []

def fcs4 : ℕ → List (ℕ × Q5)
  | 0 => fcs4_0
  | 1 => fcs4_1
  | 2 => fcs4_2
  | 3 => fcs4_3
  | 4 => fcs4_4
  | 5 => fcs4_5
  | 6 => fcs4_6
  | 7 => fcs4_7
  | 8 => fcs4_8
  | 9 => fcs4_9
  | 10 => fcs4_10
  | 11 => fcs4_11
  | 12 => fcs4_12
  | 13 => fcs4_13
  | 14 => fcs4_14
  | 15 => fcs4_15
  | 16 => fcs4_16
  | 18 => fcs4_18
  | _ => []

theorem pop4_ok (pc : ℕ) (hpc : pc < spec4.nv) (hnf : pc ∉ [17]) :
    checkPopRow spec4 (prow4 pc) pc dL4 (fcs4 pc) = true := by
  have hlt : pc < 19 := hpc
  interval_cases pc
  · exact ok4_0
  · exact ok4_1
  · exact ok4_2
  · exact ok4_3
  · exact ok4_4
  · exact ok4_5
  · exact ok4_6
  · exact ok4_7
  · exact ok4_8
  · exact ok4_9
  · exact ok4_10
  · exact ok4_11
  · exact ok4_12
  · exact ok4_13
  · exact ok4_14
  · exact ok4_15
  · exact ok4_16
  · simp at hnf
  · exact ok4_18

end B1DataL4
