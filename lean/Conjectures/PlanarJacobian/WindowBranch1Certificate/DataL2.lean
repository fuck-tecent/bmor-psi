import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL2p0
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL2p1

namespace B1DataL2
open B1Poly5 B1LayerCommon

def prow2 : ℕ → List Q5
  | 0 => prow2_0
  | 1 => prow2_1
  | 2 => prow2_2
  | 3 => prow2_3
  | 4 => prow2_4
  | 5 => prow2_5
  | 6 => prow2_6
  | 7 => prow2_7
  | 8 => prow2_8
  | 9 => prow2_9
  | 10 => prow2_10
  | 11 => prow2_11
  | 12 => prow2_12
  | 13 => prow2_13
  | 14 => prow2_14
  | 15 => prow2_15
  | 16 => prow2_16
  | 17 => prow2_17
  | _ => []

def fcs2 : ℕ → List (ℕ × Q5)
  | 0 => fcs2_0
  | 1 => fcs2_1
  | 2 => fcs2_2
  | 3 => fcs2_3
  | 4 => fcs2_4
  | 5 => fcs2_5
  | 6 => fcs2_6
  | 7 => fcs2_7
  | 8 => fcs2_8
  | 9 => fcs2_9
  | 10 => fcs2_10
  | 11 => fcs2_11
  | 12 => fcs2_12
  | 13 => fcs2_13
  | 14 => fcs2_14
  | 15 => fcs2_15
  | 16 => fcs2_16
  | 17 => fcs2_17
  | _ => []

theorem pop2_ok (pc : ℕ) (hpc : pc < spec2.nv) (hnf : pc ∉ [18, 19]) :
    checkPopRow spec2 (prow2 pc) pc dL2 (fcs2 pc) = true := by
  have hlt : pc < 20 := hpc
  interval_cases pc
  · exact ok2_0
  · exact ok2_1
  · exact ok2_2
  · exact ok2_3
  · exact ok2_4
  · exact ok2_5
  · exact ok2_6
  · exact ok2_7
  · exact ok2_8
  · exact ok2_9
  · exact ok2_10
  · exact ok2_11
  · exact ok2_12
  · exact ok2_13
  · exact ok2_14
  · exact ok2_15
  · exact ok2_16
  · exact ok2_17
  · simp at hnf
  · simp at hnf

end B1DataL2
