import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.TriangleLogSaving.Y032.PrimeGap186.StepInterval0Rows00

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part4 :
    ∀ u : Basis, (4 ≤ u.val ∧ u.val < 5) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part5 :
    ∀ u : Basis, (5 ≤ u.val ∧ u.val < 6) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part6 :
    ∀ u : Basis, (6 ≤ u.val ∧ u.val < 7) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part7 :
    ∀ u : Basis, (7 ≤ u.val ∧ u.val < 8) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

end Physical186.FaceMatrix
end
