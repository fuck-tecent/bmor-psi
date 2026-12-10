import Mathlib
import Conjectures.Goldbach.KcDeviationMultiplierCounting

/-!
# Rough numbers in an interval (for the bound (I.10.5) of the fixed-shift paper)

The integers of `(a, b]` with no prime factor up to `z` number at most
`1 + 2 (b - a) / log z + z^8 (1 + 4 log z)^4`.  This is the Selberg upper bound
`KcMult.sift_bound` with the sifting level `y = ⌊z⌋`.
-/

namespace KcShiftTII
namespace C2Red

open Finset

lemma coprime_primorial_of_rough {y m : ℕ} (hm : y < m.minFac) :
    Nat.Coprime (primorial y) m := by
  rw [Nat.coprime_comm, Nat.Coprime, ← Nat.coprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp hpm hpy
  have h1 : p ≤ y := (hp.dvd_primorial_iff).mp hpy
  have h2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  omega

/-- The rough-number count. -/
theorem rough_count_le (a b : ℕ) (z : ℝ) (hz : 2 ≤ z) (hab : a ≤ b) :
    ((((Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      1 + 2 * ((b : ℝ) - (a : ℝ)) / Real.log z + z ^ 8 * (1 + 4 * Real.log z) ^ 4 := by
  set y := ⌊z⌋₊ with hy
  have hy2 : 2 ≤ y := Nat.le_floor (by exact_mod_cast hz)
  have hyz : (y : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hzy : z < (y : ℝ) + 1 := Nat.lt_floor_add_one z
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  set S := (Finset.Ioc a (a + (b - a))).filter (fun x => (primorial y).Coprime x) with hS
  have hsub : (Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)) ⊆ insert 1 S := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with h1 | h2
    · rw [h1]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [hS, Finset.mem_filter, Nat.add_sub_cancel' hab]
      refine ⟨hm.1, coprime_primorial_of_rough ?_⟩
      have : (y : ℝ) < (m.minFac : ℝ) := lt_of_le_of_lt hyz h2
      exact_mod_cast this
  have hcard : (((Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card : ℝ) ≤
      1 + (S.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le 1 S
    have : ((Finset.Ioc a b).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card ≤ 1 + S.card := by
      omega
    exact_mod_cast this
  have hsift := KcMult.sift_bound a (b - a) y hy2
  rw [← hS] at hsift
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by push_cast [Nat.cast_sub hab]; ring
  rw [hba] at hsift
  have hba0 : 0 ≤ (b : ℝ) - (a : ℝ) := by rw [← hba]; exact Nat.cast_nonneg _
  have hlog1 : Real.log z ≤ Real.log ((y : ℝ) + 1) := Real.log_le_log hzpos hzy.le
  have hA : 2 * ((b : ℝ) - (a : ℝ)) / Real.log ((y : ℝ) + 1) ≤
      2 * ((b : ℝ) - (a : ℝ)) / Real.log z :=
    div_le_div_of_nonneg_left (by linarith) hlogz hlog1
  have hy4 : ((y ^ 4 : ℕ) : ℝ) = (y : ℝ) ^ 4 := by push_cast; ring
  have hlogy : Real.log ((y : ℝ) ^ 4) = 4 * Real.log (y : ℝ) := by
    rw [Real.log_pow]; push_cast; ring
  have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hy1
  have hlogyz : Real.log (y : ℝ) ≤ Real.log z := Real.log_le_log (by linarith) hyz
  have hB : ((y ^ 4 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 4 : ℕ) : ℝ)) ^ 4 ≤
      z ^ 8 * (1 + 4 * Real.log z) ^ 4 := by
    rw [hy4, hlogy]
    have h1 : ((y : ℝ) ^ 4) ^ 2 ≤ z ^ 8 := by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) hyz 8
    have h2 : (1 + 4 * Real.log (y : ℝ)) ^ 4 ≤ (1 + 4 * Real.log z) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

end C2Red
end KcShiftTII
