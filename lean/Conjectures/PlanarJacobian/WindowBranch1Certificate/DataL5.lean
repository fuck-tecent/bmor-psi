import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL5p0
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL5p1
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL5p2

namespace B1DataL5
open B1Poly5 B1LayerCommon

def prow5 : ℕ → List Q5
  | 0 => prow5_0
  | 1 => prow5_1
  | 2 => prow5_2
  | 3 => prow5_3
  | 4 => prow5_4
  | 5 => prow5_5
  | 6 => prow5_6
  | 7 => prow5_7
  | 8 => prow5_8
  | 9 => prow5_9
  | 10 => prow5_10
  | 11 => prow5_11
  | 12 => prow5_12
  | 13 => prow5_13
  | 14 => prow5_14
  | 15 => prow5_15
  | 16 => prow5_16
  | _ => []

def fcs5 : ℕ → List (ℕ × Q5)
  | 0 => fcs5_0
  | 1 => fcs5_1
  | 2 => fcs5_2
  | 3 => fcs5_3
  | 4 => fcs5_4
  | 5 => fcs5_5
  | 6 => fcs5_6
  | 7 => fcs5_7
  | 8 => fcs5_8
  | 9 => fcs5_9
  | 10 => fcs5_10
  | 11 => fcs5_11
  | 12 => fcs5_12
  | 13 => fcs5_13
  | 14 => fcs5_14
  | 15 => fcs5_15
  | 16 => fcs5_16
  | _ => []

theorem pop5_ok (pc : ℕ) (hpc : pc < spec5.nv) (hnf : pc ∉ []) :
    checkPopRow spec5 (prow5 pc) pc dL5 (fcs5 pc) = true := by
  have hlt : pc < 17 := hpc
  interval_cases pc
  · exact ok5_0
  · exact ok5_1
  · exact ok5_2
  · exact ok5_3
  · exact ok5_4
  · exact ok5_5
  · exact ok5_6
  · exact ok5_7
  · exact ok5_8
  · exact ok5_9
  · exact ok5_10
  · exact ok5_11
  · exact ok5_12
  · exact ok5_13
  · exact ok5_14
  · exact ok5_15
  · exact ok5_16

def cop5 : ℕ → List Q5
  | 0 => cop5_0
  | _ => []

theorem cop5_ok (i : ℕ) (hi : i < 1) : checkCopRow spec5 (cop5 i) = true := by
  interval_cases i
  · exact okCop5_0

end B1DataL5
