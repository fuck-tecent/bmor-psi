import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LiouvillePowerConvert

/-- The same scale comparison works for either parity `n=2m` or `n=2m+1`. -/
theorem rate {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : n ≤ 3*m) (s : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    a/(m:ℝ)^s ≤ ((3:ℝ)^s*a)/(n:ℝ)^s := by
  have hnr : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ a*(3*(m:ℝ))^s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnr s) ha
       _ = _ := by rw [mul_pow]; ring

/-- Absorb both the Gram square-root and the two possible leading-coefficient
losses into one field-dependent constant. -/
theorem gram {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ 3*m) (s : ℕ)
    {q A X Y : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ A) (hx : 0 ≤ X) (_hy : 0 ≤ Y) :
    q^2 * X * Y^2 * (A/(m:ℝ)^(2*s)) ≤
      X*(Y*((q*(3:ℝ)^s*(A+1))/(n:ℝ)^s))^2 := by
  have H := rate hm hn hnm (2*s) A ha
  have hA : A ≤ (A+1)^2 := by nlinarith [sq_nonneg A]
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  calc _ ≤ q^2*X*Y^2 * (((3:ℝ)^(2*s)*A)/(n:ℝ)^(2*s)) := mul_le_mul_of_nonneg_left H (by positivity)
       _ ≤ q^2*X*Y^2 * (((3:ℝ)^(2*s)*(A+1)^2)/(n:ℝ)^(2*s)) := by gcongr
       _ = _ := by rw [Nat.mul_comm 2, pow_mul, pow_mul]; ring

/-- Converting `log m/m` to the polynomial degree keeps one fixed factor of three. -/
theorem density {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hnm : n ≤ 3*m)
    (a : ℝ) (ha : 0 ≤ a) : a*Real.log (m:ℝ)/(m:ℝ) ≤ 3*a*Real.log (n:ℝ)/(n:ℝ) := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hlog := Real.log_le_log (by positivity : 0 < (m:ℝ)) (show (m:ℝ) ≤ n by exact_mod_cast hmn)
  have H := rate (by omega : 0<m) (by omega : 0<n) hnm 1 (a*Real.log (m:ℝ)) (mul_nonneg ha (Real.log_nonneg hm'.le))
  simp only [pow_one] at H
  exact H.trans (div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hlog ha]) (Nat.cast_nonneg _))

end LiouvillePowerConvert
