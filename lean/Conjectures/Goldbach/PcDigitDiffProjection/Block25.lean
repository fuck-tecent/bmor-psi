import Conjectures.Goldbach.PcDigitDiffProjection.Block24

namespace DigitCover.Ribbon.Score
theorem r127s125n9 : r127s125.tasks 9 6 = true := by decide +kernel
theorem r127s125n15 : r127s125.tasks 15 6 = true := by decide +kernel
theorem r127s125n21 : r127s125.tasks 21 6 = true := by decide +kernel
theorem r127s125n27 : r127s125.tasks 27 6 = true := by decide +kernel
theorem r127s125n33 : r127s125.tasks 33 6 = true := by decide +kernel
theorem r127s125n39 : r127s125.tasks 39 6 = true := by decide +kernel
theorem r127s125n45 : r127s125.tasks 45 6 = true := by decide +kernel
theorem r127s125n51 : r127s125.tasks 51 6 = true := by decide +kernel
theorem r127s125n57 : r127s125.tasks 57 6 = true := by decide +kernel
theorem r127s125n63 : r127s125.tasks 63 1 = true := by decide +kernel

theorem r127s125_ok : r127s125.RangeTest 64 :=
  Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (r127s125ok9) r127s125n9) r127s125n15) r127s125n21) r127s125n27) r127s125n33) r127s125n39) r127s125n45) r127s125n51) r127s125n57) r127s125n63


end DigitCover.Ribbon.Score
