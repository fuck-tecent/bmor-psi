import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsLevel
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsPanel0
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsPanel1
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsPanel2
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsPanel3

/- TwoPressureRowsTests -/
section

/-! The certified detectors for the upper semicircle at all selected radii. -/

namespace Lin2.Pressure

theorem angle_tests (i : Fin 25) :
    ∀ t ∈ Grid.angles, Test ((t.1:ℝ)/240) ((t.2:ℝ)/10000) (net[i.val]!).val := by
  apply Rows.to_test i.isLt
  fin_cases i
  · exact Rows.result0
  · exact Rows.result1
  · exact Rows.result2
  · exact Rows.result3
  · exact Rows.result4
  · exact Rows.result5
  · exact Rows.result6
  · exact Rows.result7
  · exact Rows.result8
  · exact Rows.result9
  · exact Rows.result10
  · exact Rows.result11
  · exact Rows.result12
  · exact Rows.result13
  · exact Rows.result14
  · exact Rows.result15
  · exact Rows.result16
  · exact Rows.result17
  · exact Rows.result18
  · exact Rows.result19
  · exact Rows.result20
  · exact Rows.result21
  · exact Rows.result22
  · exact Rows.result23
  · exact Rows.result24

end Lin2.Pressure

end
