import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.Cuts.Refute9d7044872869837904fd2b0b.PrimeGap186.StepInterval0
import Conjectures.Cuts.Refute9d7044872869837904fd2b0b.PrimeGap186.StepInterval1

section
namespace Physical186.FaceMatrix
open PrimeGap186

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part0 :
    ∀ u : Basis, (0 ≤ u.val ∧ u.val < 1) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part1 :
    ∀ u : Basis, (1 ≤ u.val ∧ u.val < 2) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part2 :
    ∀ u : Basis, (2 ≤ u.val ∧ u.val < 3) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part3 :
    ∀ u : Basis, (3 ≤ u.val ∧ u.val < 4) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part4 :
    ∀ u : Basis, (4 ≤ u.val ∧ u.val < 5) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part5 :
    ∀ u : Basis, (5 ≤ u.val ∧ u.val < 6) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part6 :
    ∀ u : Basis, (6 ≤ u.val ∧ u.val < 7) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def intervalJoint2Part7 :
    ∀ u : Basis, (7 ≤ u.val ∧ u.val < 8) →
      jointCheck FiberTable.intervalNum 2 u (Raw192.strip2 u)
        (lowerRad 2 u) (upperRad 2 u) = true := by
  decide +kernel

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

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem capRows2 :
    (Valid 2 (inflate Raw192.strip2)) ∧
    (Covered true 2 (lowerRad 2)) ∧
    (Covered false 2 (upperRad 2)) := by
  apply jointCovered FiberTable.intervalNum_eq
  intro u
  fin_cases u
  · exact intervalJoint2Part0 _ (by decide)
  · exact intervalJoint2Part1 _ (by decide)
  · exact intervalJoint2Part2 _ (by decide)
  · exact intervalJoint2Part3 _ (by decide)
  · exact intervalJoint2Part4 _ (by decide)
  · exact intervalJoint2Part5 _ (by decide)
  · exact intervalJoint2Part6 _ (by decide)
  · exact intervalJoint2Part7 _ (by decide)
  · exact intervalJoint2Part8 _ (by decide)
  · exact intervalJoint2Part9 _ (by decide)
  · exact intervalJoint2Part10 _ (by decide)

theorem directId2 : Valid 2 (inflate Raw192.strip2) := capRows2.1

theorem testlower2 : Covered true 2 (lowerRad 2) := capRows2.2.1

theorem testupper2 : Covered false 2 (upperRad 2) := capRows2.2.2

end Physical186.FaceMatrix
end

section
open PrimeGap186

namespace Physical186.FaceMatrix
open FiberTable PackedNat

theorem strip_valid (s : Fin 3) : Valid s (strip s) := by
  fin_cases s
  · exact directId0
  · exact directId1
  · exact directId2

theorem lower_checked (s : Fin 3) : Covered true s (lowerRad s) := by
  fin_cases s
  · exact testlower0
  · exact testlower1
  · exact testlower2

theorem upper_checked (s : Fin 3) : Covered false s (upperRad s) := by
  fin_cases s
  · exact testupper0
  · exact testupper1
  · exact testupper2

theorem lowerRad_lt (s : Fin 3) (u : Basis) {j : ℕ} (hi : j < N) :
    get lane (lowerRad s u) j < 2^48 :=
  radial_size (lower_checked s u) hi

theorem upperRad_lt (s : Fin 3) (u : Basis) {j : ℕ} (hi : j < N) :
    get lane (upperRad s u) j < 2^48 :=
  radial_size (upper_checked s u) hi

theorem radius_bounds (s : Fin 3) (u : Basis) {j : ℕ} (hi : j < N) :
    ((entry (strip s u) j:ℝ)-get lane (lowerRad s u) j)/2^54 ≤
      prefixCoeff s j u / (trialMesh:ℝ) ∧
    prefixCoeff s j u / (trialMesh:ℝ) ≤
      ((entry (strip s u) j:ℝ)+1+get lane (upperRad s u) j)/2^54 :=
  radius_from_digits (strip_valid s u) (lower_checked s u) (upper_checked s u) hi

end Physical186.FaceMatrix
end

section
/-! The compact table is already reversed. A backwards window uses a single
shift and a mask, and may be widened after extraction. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat

theorem rawStrip_valid (s : Fin 3) : Valid s (inflate (rawStrip s)) := by
  fin_cases s
  · exact directId0
  · exact directId1
  · exact directId2

def revCenter (s : Fin 3) (u : Basis) (first len : ℕ) :=
  window 192 (N-(first+len)) len (rawStrip s u)

theorem revCenter_get (s : Fin 3) (u : Basis) {first len i : ℕ}
    (h : first+len ≤ N) (hi : i < len) :
    get 192 (revCenter s u first len) i =
      get 832 (inflate (rawStrip s) u) (first+(len-1-i)) := by
  rw [revCenter,window_in hi,inflate,get_liftRaw (by omega)]
  rw [show N-(first+len)+i=N-1-(first+(len-1-i)) by omega]

theorem revCenter_lt (s : Fin 3) (u : Basis) {first len i : ℕ}
    (h : first+len ≤ N) (hi : i < len) :
    get 192 (revCenter s u first len) i < 2^96 := by
  rw [revCenter_get s u h hi]
  exact width (rawStrip_valid s u) (by omega)

theorem revCenter_packed (s : Fin 3) (u : Basis) (first len : ℕ) :
    revCenter s u first len = pack (2^192) len (get 192 (revCenter s u first len)) := by
  rw [pack_get,Nat.mod_eq_of_lt]
  rw [revCenter,window_pack]
  exact pack_lt _ (fun _ _ => get_lt ..)

theorem revCenter_product (s : Fin 3) (u v : Basis) {first len : ℕ}
    (h : first+len ≤ N) :
    fastHadamard 192 len 96 (revCenter s u first len) (revCenter s v first len) =
      pack (2^192) len (fun i => get 832 (inflate (rawStrip s) u) (first+(len-1-i)) *
        get 832 (inflate (rawStrip s) v) (first+(len-1-i))) := by
  rw [fastHadamard_eq (by decide) (fun _ => revCenter_lt s u h) (fun _ => revCenter_lt s v h),
    pack,pack]
  exact sum_congr rfl fun i hi => by
    rw [revCenter_get s u h (mem_range.mp hi),revCenter_get s v h (mem_range.mp hi)]

end Physical186.FaceMatrix
end
