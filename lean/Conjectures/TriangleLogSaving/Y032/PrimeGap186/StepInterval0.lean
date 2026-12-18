import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.TriangleLogSaving.Y032.PrimeGap186.StepInterval0Rows08

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem capRows0 :
    (Valid 0 (inflate Raw192.strip0)) ∧
    (Covered true 0 (lowerRad 0)) ∧
    (Covered false 0 (upperRad 0)) := by
  apply jointCovered FiberTable.intervalNum_eq
  intro u
  fin_cases u
  · exact intervalJoint0Part0 _ (by decide)
  · exact intervalJoint0Part1 _ (by decide)
  · exact intervalJoint0Part2 _ (by decide)
  · exact intervalJoint0Part3 _ (by decide)
  · exact intervalJoint0Part4 _ (by decide)
  · exact intervalJoint0Part5 _ (by decide)
  · exact intervalJoint0Part6 _ (by decide)
  · exact intervalJoint0Part7 _ (by decide)
  · exact intervalJoint0Part8 _ (by decide)
  · exact intervalJoint0Part9 _ (by decide)
  · exact intervalJoint0Part10 _ (by decide)

theorem directId0 : Valid 0 (inflate Raw192.strip0) := capRows0.1

theorem testlower0 : Covered true 0 (lowerRad 0) := capRows0.2.1

theorem testupper0 : Covered false 0 (upperRad 0) := capRows0.2.2

end Physical186.FaceMatrix
end
