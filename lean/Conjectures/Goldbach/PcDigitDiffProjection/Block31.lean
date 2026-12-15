import Conjectures.Goldbach.PcDigitDiffProjection.Block30

namespace DigitCover.Ribbon.Score
theorem r131s131n9 : r131s131.tasks 9 6 = true := by decide +kernel
theorem r131s131n15 : r131s131.tasks 15 6 = true := by decide +kernel
theorem r131s131n21 : r131s131.tasks 21 6 = true := by decide +kernel
theorem r131s131n27 : r131s131.tasks 27 6 = true := by decide +kernel
theorem r131s131n33 : r131s131.tasks 33 6 = true := by decide +kernel
theorem r131s131n39 : r131s131.tasks 39 6 = true := by decide +kernel
theorem r131s131n45 : r131s131.tasks 45 6 = true := by decide +kernel
theorem r131s131n51 : r131s131.tasks 51 6 = true := by decide +kernel
theorem r131s131n57 : r131s131.tasks 57 5 = true := by decide +kernel

theorem r131s131ok62 : r131s131.RangeTest 62 :=
  Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (Rig.concat (r131s131ok9) r131s131n9) r131s131n15) r131s131n21) r131s131n27) r131s131n33) r131s131n39) r131s131n45) r131s131n51) r131s131n57


end DigitCover.Ribbon.Score
