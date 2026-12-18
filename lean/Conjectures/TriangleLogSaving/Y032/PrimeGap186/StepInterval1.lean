import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.TriangleLogSaving.Y032.PrimeGap186.StepInterval1Rows08

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem capRows1 :
    (Valid 1 (inflate Raw192.strip1)) ∧
    (Covered true 1 (lowerRad 1)) ∧
    (Covered false 1 (upperRad 1)) := by
  apply jointCovered FiberTable.intervalNum_eq
  intro u
  fin_cases u
  · exact intervalJoint1Part0 _ (by decide)
  · exact intervalJoint1Part1 _ (by decide)
  · exact intervalJoint1Part2 _ (by decide)
  · exact intervalJoint1Part3 _ (by decide)
  · exact intervalJoint1Part4 _ (by decide)
  · exact intervalJoint1Part5 _ (by decide)
  · exact intervalJoint1Part6 _ (by decide)
  · exact intervalJoint1Part7 _ (by decide)
  · exact intervalJoint1Part8 _ (by decide)
  · exact intervalJoint1Part9 _ (by decide)
  · exact intervalJoint1Part10 _ (by decide)

theorem directId1 : Valid 1 (inflate Raw192.strip1) := capRows1.1

theorem testlower1 : Covered true 1 (lowerRad 1) := capRows1.2.1

theorem testupper1 : Covered false 1 (upperRad 1) := capRows1.2.2

end Physical186.FaceMatrix
end
