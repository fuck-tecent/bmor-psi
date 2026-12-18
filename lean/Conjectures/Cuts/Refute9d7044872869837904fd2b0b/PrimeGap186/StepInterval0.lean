import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part0 :
    ∀ u : Basis, (0 ≤ u.val ∧ u.val < 1) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part1 :
    ∀ u : Basis, (1 ≤ u.val ∧ u.val < 2) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part2 :
    ∀ u : Basis, (2 ≤ u.val ∧ u.val < 3) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part3 :
    ∀ u : Basis, (3 ≤ u.val ∧ u.val < 4) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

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

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part8 :
    ∀ u : Basis, (8 ≤ u.val ∧ u.val < 9) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part9 :
    ∀ u : Basis, (9 ≤ u.val ∧ u.val < 10) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint0Part10 :
    ∀ u : Basis, (10 ≤ u.val ∧ u.val < 11) →
      jointCheck FiberTable.intervalNum 0 u (Raw192.strip0 u)
        (lowerRad 0 u) (upperRad 0 u) = true := by
  decide +kernel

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
