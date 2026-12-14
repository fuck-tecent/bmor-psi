import Mathlib

namespace Rough
open Finset Real Filter

private theorem size_card (Y : ℕ) (S : Finset ℕ) (a b : ℕ) (ha : 0 < a)
    (h : ∀ d ∈ S, 1 ≤ d ∧ d^a ≤ Y^b) : (S.card:ℝ) ≤ (Y:ℝ)^((b:ℝ)/a) := by
  have u : S ⊆ Icc 1 ⌊(Y:ℝ)^((b:ℝ)/a)⌋₊ := by
    intro d hd
    refine mem_Icc.mpr ⟨(h d hd).1,Nat.le_floor ?_⟩
    rw [div_eq_mul_inv,Real.rpow_mul (by positivity),Real.rpow_natCast,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast (h d hd).2
  have k : S.card ≤ ⌊(Y:ℝ)^((b:ℝ)/a)⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card u
  exact (Nat.cast_le.mpr k).trans (Nat.floor_le (by positivity))

theorem size (Y : ℕ) (R : Finset ℕ) (D : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 1 ≤ r ∧ r^24 ≤ Y)
    (hd : ∀ r ∈ R, ∀ d ∈ D r, 1 ≤ d ∧ d^20 ≤ Y^9)
    (Z : ℝ) (hz : 0 ≤ Z) (f : ℕ → ℕ → ℝ)
    (e : ∀ r ∈ R, ∀ d ∈ D r, f r d ≤ Z) :
    (∑ r ∈ R, ∑ d ∈ D r, f r d) ≤ (Y:ℝ)^(1/24:ℝ) * ((Y:ℝ)^(9/20:ℝ)*Z) := by
  have b : (R.card:ℝ) ≤ (Y:ℝ)^(1/24:ℝ) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      size_card Y R 24 1 (by decide) (fun r h => by simpa using hr r h)
  calc
    _ ≤ ∑ _r ∈ R, (Y:ℝ)^(9/20:ℝ)*Z := by
      refine sum_le_sum fun r h => ?_
      have c := size_card Y (D r) 20 9 (by decide) (hd r h)
      calc
        _ ≤ ∑ _d ∈ D r, Z := sum_le_sum (fun _ h' => e r h _ h')
        _ = ((D r).card:ℝ)*Z := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using c) hz
    _ = (R.card:ℝ) * _ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)

theorem modulus_bound (Y r d : ℕ) (h : 1 < Y) (a : r^24 ≤ Y) (b : d^20 ≤ Y^9) :
    r*d ≤ Y := by
  apply le_of_pow_le_pow_left₀ (by decide : (120:ℕ) ≠ 0) (Nat.zero_le Y)
  calc
    (r*d)^120 = (r^24)^5 * (d^20)^6 := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ Y^5 * (Y^9)^6 := Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)
    _ = Y^59 := by rw [← pow_mul,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ h.le (by decide)

end Rough

