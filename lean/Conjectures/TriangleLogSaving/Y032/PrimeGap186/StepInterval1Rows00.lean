import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.TriangleLogSaving.Y032.PrimeGap186.StepInterval0

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part0 :
    ∀ u : Basis, (0 ≤ u.val ∧ u.val < 1) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part1 :
    ∀ u : Basis, (1 ≤ u.val ∧ u.val < 2) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part2 :
    ∀ u : Basis, (2 ≤ u.val ∧ u.val < 3) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part3 :
    ∀ u : Basis, (3 ≤ u.val ∧ u.val < 4) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

end Physical186.FaceMatrix
end
