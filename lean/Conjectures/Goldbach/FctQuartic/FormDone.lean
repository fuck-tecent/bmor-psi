import Mathlib
import Conjectures.Goldbach.FctQuartic.F111B1
import Conjectures.Goldbach.FctQuartic.F111B129
import Conjectures.Goldbach.FctQuartic.F111B257
import Conjectures.Goldbach.FctQuartic.F111B385
import Conjectures.Goldbach.FctQuartic.F111B513
import Conjectures.Goldbach.FctQuartic.F111B641
import Conjectures.Goldbach.FctQuartic.F111B769
import Conjectures.Goldbach.FctQuartic.F111B897
import Conjectures.Goldbach.FctQuartic.F107B1
import Conjectures.Goldbach.FctQuartic.F107B129
import Conjectures.Goldbach.FctQuartic.F107B257
import Conjectures.Goldbach.FctQuartic.F107B385
import Conjectures.Goldbach.FctQuartic.F101B1
import Conjectures.Goldbach.FctQuartic.F117B1
import Conjectures.Goldbach.FctQuartic.F001B1
import Conjectures.Goldbach.FctQuartic.F001B193
import Conjectures.Goldbach.FctQuartic.F001B385
import Conjectures.Goldbach.FctQuartic.F001B577
import Conjectures.Goldbach.FctQuartic.F001B769
import Conjectures.Goldbach.FctQuartic.F001B961
import Conjectures.Goldbach.FctQuartic.F007B1
import Conjectures.Goldbach.FctQuartic.F007B129
import Conjectures.Goldbach.FctQuartic.F007B257
import Conjectures.Goldbach.FctQuartic.F007B385
namespace Quartic.Forms
lemma line {g n : Bool} {c i l a : ℕ} (h : check g n c i l) (h1 : i ≤ a) (h2 : a < i+l) : row g n c a :=
  List.all_eq_true.mp h a (List.mem_range'.mpr ⟨a-i,by omega,by omega⟩)
theorem okF111 (a : ℕ) (ha : 0 < a) (hb : 1*a^2 ≤ 1048576) : row true true 1 a := by
  have h : a ≤ 1024 := by
    by_contra! hn
    exact (by decide : 1048576 < 1*1025^2).not_ge
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans hb)
  by_cases h1 : a < 129
  · exact line doneF111B1 (by omega) (by omega)
  by_cases h129 : a < 257
  · exact line doneF111B129 (by omega) (by omega)
  by_cases h257 : a < 385
  · exact line doneF111B257 (by omega) (by omega)
  by_cases h385 : a < 513
  · exact line doneF111B385 (by omega) (by omega)
  by_cases h513 : a < 641
  · exact line doneF111B513 (by omega) (by omega)
  by_cases h641 : a < 769
  · exact line doneF111B641 (by omega) (by omega)
  by_cases h769 : a < 897
  · exact line doneF111B769 (by omega) (by omega)
  exact line doneF111B897 (by omega) (by omega)
theorem okF107 (a : ℕ) (ha : 0 < a) (hb : 7*a^2 ≤ 1048576) : row true false 7 a := by
  have h : a ≤ 387 := by
    by_contra! hn
    exact (by decide : 1048576 < 7*388^2).not_ge
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans hb)
  by_cases h1 : a < 129
  · exact line doneF107B1 (by omega) (by omega)
  by_cases h129 : a < 257
  · exact line doneF107B129 (by omega) (by omega)
  by_cases h257 : a < 385
  · exact line doneF107B257 (by omega) (by omega)
  exact line doneF107B385 (by omega) (by omega)
theorem okF101 (a : ℕ) (ha : 0 < a) (hb : 1*a^2 ≤ 1048576) : row true false 1 a := by
  have h : a ≤ 1024 := by
    by_contra! hn
    exact (by decide : 1048576 < 1*1025^2).not_ge
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans hb)
  exact line doneF101B1 (by omega) (by omega)
theorem okF117 (a : ℕ) (ha : 0 < a) (hb : 7*a^2 ≤ 1048576) : row true true 7 a := by
  have h : a ≤ 387 := by
    by_contra! hn
    exact (by decide : 1048576 < 7*388^2).not_ge
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans hb)
  exact line doneF117B1 (by omega) (by omega)
theorem okF001 (a : ℕ) (ha : 0 < a) (hb : 1*a^2 ≤ 1157721) : row false false 1 a := by
  have h : a ≤ 1075 := by
    by_contra! hn
    exact (by decide : 1157721 < 1*1076^2).not_ge
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans hb)
  by_cases h1 : a < 193
  · exact line doneF001B1 (by omega) (by omega)
  by_cases h193 : a < 385
  · exact line doneF001B193 (by omega) (by omega)
  by_cases h385 : a < 577
  · exact line doneF001B385 (by omega) (by omega)
  by_cases h577 : a < 769
  · exact line doneF001B577 (by omega) (by omega)
  by_cases h769 : a < 961
  · exact line doneF001B769 (by omega) (by omega)
  exact line doneF001B961 (by omega) (by omega)
theorem okF007 (a : ℕ) (ha : 0 < a) (hb : 7*a^2 ≤ 1157721) : row false false 7 a := by
  have h : a ≤ 406 := by
    by_contra! hn
    exact (by decide : 1157721 < 7*407^2).not_ge
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans hb)
  by_cases h1 : a < 129
  · exact line doneF007B1 (by omega) (by omega)
  by_cases h129 : a < 257
  · exact line doneF007B129 (by omega) (by omega)
  by_cases h257 : a < 385
  · exact line doneF007B257 (by omega) (by omega)
  exact line doneF007B385 (by omega) (by omega)
end Quartic.Forms
