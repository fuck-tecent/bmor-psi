import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace DeltaSquare1975

variable (a : ℕ → ℤ) (P : ℤ) (h0 : a 0 = 1)
  (hr : ∀ n, a (n+2) = a 1 * a (n+1) - P*a n)

include h0 hr in
theorem energy (n : ℕ) :
    a (n+1)^2 - a 1*a (n+1)*a n + P*a n^2 = P^(n+1) := by
  induction n with
  | zero => simp [h0, sq]
  | succ n ih =>
    rw [show n.succ+1=n+2 from rfl,hr n,pow_succ P (n.succ),← ih]
    ring

private theorem step (t x y m D : ℤ) (hm : 0 < m) (ht : t^2 ≤ 4*P)
    (hx : P*x^2 ≤ m^2*D) (he : y^2-t*y*x+P*x^2=D) : y^2 ≤ (m+1)^2*D := by
  have h₁ : (2*y-t*x)^2 ≤ 4*D := by
    nlinarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg x)]
  have h₂ : (t*x)^2 ≤ 4*m^2*D := by
    nlinarith only [hx,mul_le_mul_of_nonneg_right ht (sq_nonneg x)]
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m*(m+1) by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m+1 by positivity),
    sq_nonneg (m*(2*y-t*x)-t*x)]

include h0 hr in
theorem bound (hp : 0 < P) (ht : a 1 ^ 2 ≤ 4 * P) (n : ℕ) :
    a n ^ 2 ≤ ((n:ℤ)+1)^2 * P^n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast
    apply step P (a 1) (a n) _ _ _ (by positivity) ht _ (energy a P h0 hr n)
    rw [pow_succ P n]
    nlinarith only [mul_le_mul_of_nonneg_left ih hp.le]

include h0 hr in
theorem normalized (hp : 0 < P) (n : ℕ) :
    (a (n+2) : ℂ)^2/(P : ℂ)^(n+2) =
    ((a 1 : ℂ)^2/P-2)*((a (n+1):ℂ)^2/(P : ℂ)^(n+1)) - (a n:ℂ)^2/(P:ℂ)^n + 2 := by
  have he : (a (n+1):ℂ)^2 - (a 1:ℂ)*a (n+1)*a n + (P:ℂ)*(a n:ℂ)^2 =
      (P:ℂ)^(n+1) := by exact_mod_cast energy a P h0 hr n
  have hn : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hr n]
  push_cast
  rw [pow_succ _ (n+1),pow_succ _ n]
  rw [pow_succ] at he
  field_simp
  linear_combination 2 * (P:ℂ) * he

end DeltaSquare1975

namespace DeltaSquare1975

theorem sum_formula (b : ℕ → ℂ) (h0 : b 0 = 1)
    (hr : ∀ n, b (n+2) = (b 1 - 2) * b (n+1) - b n + 2)
    (hb : ∀ n : ℕ, ‖b n‖ ≤ ((n:ℝ)+1)^2) (u : ℂ) (hu : ‖u‖ < 1) :
    HasSum (fun r => b r*u^r) ((1+u)/((1-u)*(1-(b 1-2)*u+u^2))) := by
  have hs : Summable (fun n => b n * u^n) := by
    apply Summable.of_norm_bounded
      (((summable_norm_pow_mul_geometric_of_norm_lt_one 2 hu).add
        ((summable_norm_pow_mul_geometric_of_norm_lt_one 1 hu).add
          (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hu))).add
            (summable_norm_pow_mul_geometric_of_norm_lt_one 0 hu))
    intro n
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    nlinarith only [mul_le_mul_of_nonneg_right (hb n) (pow_nonneg (norm_nonneg u) n)]
  let s := ∑' n, b n * u^n
  have h : HasSum (fun n => b n * u^n) s := hs.hasSum
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, pow_zero, pow_one, zero_add,
    one_mul] at h1 h2
  have ht : s-(1+b 1*u) = (b 1-2)*u*(s-1) - u^2*s + 2*u^2*(1-u)⁻¹ := by
    apply h2.unique
    apply (((h1.mul_left ((b 1-2)*u)).sub (h.mul_left (u^2))).add
      ((hasSum_geometric_of_norm_lt_one hu).mul_left (2*u^2))).congr_fun
    intro n
    rw [hr n, pow_add, pow_add]
    ring
  have hne : 1-u ≠ 0 := sub_ne_zero.mpr (by intro hh; rw [← hh,norm_one] at hu; exact hu.false)
  have hx : s*((1-u)*(1-(b 1-2)*u+u^2)) = 1+u := by
    have hi := mul_inv_cancel₀ hne
    linear_combination (1-u)*ht + 2*u^2*hi
  have hnu : 1+u ≠ 0 := by
    intro hz
    have hh : u = -1 := by linear_combination hz
    rw [hh,norm_neg,norm_one] at hu
    exact hu.false
  have hden : (1-u)*(1-(b 1-2)*u+u^2) ≠ 0 :=
    right_ne_zero_of_mul (hx.symm ▸ hnu : s*((1-u)*(1-(b 1-2)*u+u^2)) ≠ 0)
  rw [← (eq_div_iff hden).mpr hx]
  exact h

end DeltaSquare1975
