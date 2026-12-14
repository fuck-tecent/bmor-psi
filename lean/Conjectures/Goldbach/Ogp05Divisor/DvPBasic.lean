import Conjectures.Goldbach.Ogp05Divisor.DvBase

open Finset GaussDisk GaussianChen
open scoped Classical
noncomputable section
namespace Dv05

theorem b_zero : b 0 = 0 := by simp [b]

theorem b_one : b 1 = 1 := Nat.prime_two.factorization_self

theorem o_zero : o 0 = 1 := by rw [o,b_zero]; rfl

theorem o_one : o 1 = 1 := by rw [o,b_one]; rfl

theorem o_two : o 2 = 3 := by
  have hb : b 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)
  rw [o,hb]
  rfl

theorem b_div (h : ℕ) : 2^b h ∣ h+1 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+1 ≠ 0)).mpr le_rfl

theorem b_le (h : ℕ) : b h ≤ h := by
  have h₁ := Nat.le_of_dvd (by omega : 0 < h+1) (b_div h)
  have h₂ := Nat.lt_two_pow_self (n:=b h)
  omega

theorem o_pos (h : ℕ) : 0 < o h :=
  Nat.div_pos (Nat.le_of_dvd (by omega : 0 < h+1) (b_div h)) (by positivity)

theorem b_mul_o (h : ℕ) : 2^b h * o h = h + 1 := Nat.mul_div_cancel' (b_div h)

theorem o_odd (h : ℕ) : ¬ 2 ∣ o h := by
  intro hd
  have hdiv : 2^(b h+1) ∣ h+1 := by
    rw [pow_succ]
    exact (mul_dvd_mul_left (2 ^ b h) hd).trans (dvd_of_eq (b_mul_o h))
  have hx : b h+1 ≤ b h :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+1 ≠ 0)).mp hdiv
  omega

end Dv05
