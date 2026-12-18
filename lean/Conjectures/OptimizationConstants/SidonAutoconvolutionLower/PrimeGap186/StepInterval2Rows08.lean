import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.PrimeGap186.StepInterval2Rows04

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part8 :
    ∀ u : Basis, (8 ≤ u.val ∧ u.val < 9) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part9 :
    ∀ u : Basis, (9 ≤ u.val ∧ u.val < 10) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part10 :
    ∀ u : Basis, (10 ≤ u.val ∧ u.val < 11) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

end Physical186.FaceMatrix
end
