import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.Cuts.Refute9d7044872869837904fd2b0b.PrimeGap186.StepInterval0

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

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part4 :
    ∀ u : Basis, (4 ≤ u.val ∧ u.val < 5) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part5 :
    ∀ u : Basis, (5 ≤ u.val ∧ u.val < 6) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part6 :
    ∀ u : Basis, (6 ≤ u.val ∧ u.val < 7) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part7 :
    ∀ u : Basis, (7 ≤ u.val ∧ u.val < 8) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part8 :
    ∀ u : Basis, (8 ≤ u.val ∧ u.val < 9) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part9 :
    ∀ u : Basis, (9 ≤ u.val ∧ u.val < 10) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint1Part10 :
    ∀ u : Basis, (10 ≤ u.val ∧ u.val < 11) →
      jointCheck FiberTable.intervalNum 1 u (Raw192.strip1 u)
        (lowerRad 1 u) (upperRad 1 u) = true := by
  decide +kernel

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
