import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigDefs

namespace TFI.Rig

open Finset
variable {q : ℕ} [Fact q.Prime]

@[simp] theorem χ_zero : χ (0 : ZMod q) = 0 := by
  simp [χ]

@[simp] theorem χ_one : χ (1 : ZMod q) = 1 := by
  simp [χ]

theorem χ_mul (x y : ZMod q) : χ (x*y) = χ x * χ y := by
  simp only [χ, map_mul, Int.cast_mul]

theorem χ_sq_nonzero {z : ZMod q} (hz : z ≠ 0) : χ z ^ 2 = 1 := by
  unfold χ
  exact_mod_cast quadraticChar_sq_one hz

theorem χ_sq (z : ZMod q) : χ z ^ 2 = if z = 0 then 0 else 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [ite_eq_right hz, χ_sq_nonzero hz]

theorem χ_abs (z : ZMod q) : |χ z| ≤ 1 := by
  rw [abs_le]
  have h := χ_sq z
  split at h <;> constructor <;> nlinarith

theorem χ_neg (h8 : q % 8 = 3) (z : ZMod q) : χ (-z) = -χ z := by
  have h : legendreSym q (-1) = -1 :=
    (legendreSym.at_neg_one (p := q) (by omega)).trans
      (ZMod.χ₄_nat_three_mod_four (by omega))
  have h' : χ (-1 : ZMod q) = -1 := by
    unfold legendreSym at h
    push_cast at h
    unfold χ
    exact_mod_cast h
  rw [← neg_one_mul z, χ_mul, h', neg_one_mul]

theorem χ_two (h8 : q % 8 = 3) : χ (2 : ZMod q) = -1 := by
  have h : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8, show q % 2 ≠ 0 by omega]
  unfold legendreSym at h
  push_cast at h
  unfold χ
  exact_mod_cast h

theorem χ_sum (h8 : q % 8 = 3) : ∑ z : ZMod q, χ z = 0 := by
  simp only [χ, ← Int.cast_sum]
  rw [quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega), Int.cast_zero]

end TFI.Rig
