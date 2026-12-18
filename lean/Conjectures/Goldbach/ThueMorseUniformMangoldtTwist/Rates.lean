import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Digits

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

def F (m : ℕ) (x : ℝ) := ‖fHatR 2 (1/2) m x‖
def s (x : ℝ) := |Real.sin (Real.pi * x)|

lemma Fnn (m : ℕ) (x : ℝ) : 0 ≤ F m x := norm_nonneg _
lemma half : eAdd (1/2) = -1 := by
  unfold eAdd
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

lemma phi (x : ℝ) : phiDigit 2 (1/2) x = s x := by
  unfold phiDigit phiC s
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, eAdd_zero, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [sub_eq_add_neg, eAdd_add, half, neg_one_mul, ← sub_eq_add_neg, norm_mul,
    norm_div, norm_one, Complex.norm_ofNat, norm_sub_rev]
  have h : eAdd (-x) = Complex.exp (Complex.I * ((-2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eAdd
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show -2 * Real.pi * x / 2 = -(Real.pi * x) by ring, Real.sin_neg, abs_neg]
  ring

lemma Fs (m : ℕ) (x : ℝ) : F (m+1) x = F m x * s (x / 2^(m+1)) := by
  unfold F
  rw [fHatR_succ (by decide : 2 ≤ 2), norm_mul]
  change _ * phiDigit 2 (1/2) _ = _
  rw [phi, Nat.cast_ofNat]

lemma F_shift (m k : ℕ) (x : ℝ) : F m (k * (2:ℝ)^m + x) = F m x := by
  unfold F
  rw [norm_fHatR_eq_prod_phi (by decide : 2 ≤ 2), norm_fHatR_eq_prod_phi (by decide : 2 ≤ 2)]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i+1 ≤ m := mem_range.mp hi
  have e : ((k:ℝ) * (2:ℝ)^m + x) / (↑(2:ℕ):ℝ)^(i+1) =
      x / (↑(2:ℕ):ℝ)^(i+1) + (((k*2^(m-(i+1)):ℕ):ℤ):ℝ) := by
    push_cast
    rw [show (2:ℝ)^m = 2^(m-(i+1)) * (2:ℝ)^(i+1) by rw [← pow_add, Nat.sub_add_cancel hi']]
    field_simp
    ring
  rw [e, phiDigit_periodic]

lemma F_split (m n k : ℕ) (x : ℝ) :
    F (m+n) (k * (2:ℝ)^m + x) = F m x * F n (k + x / (2:ℝ)^m) := by
  induction n with
  | zero => simp [F_shift, show ∀ y, F 0 y = 1 by simp [F, fHatR_zero]]
  | succ n ih =>
    rw [← Nat.add_assoc, Fs, ih, Fs n, mul_assoc, Nat.add_assoc m n 1, pow_add (2:ℝ) m (n+1)]
    congr 3
    <;> field_simp <;> ring

lemma twist_hat (m : ℕ) (α : ℝ) (k : ℕ) :
    ‖fHat 2 α m k‖ = F m (k + (-α * 2^m)) := by
  unfold F fHat fHatR
  refine congrArg (fun z : ℂ => ‖((1:ℂ) / ((2:ℕ) : ℂ)^m) * z‖) ?_
  refine sum_congr rfl fun j _ => ?_
  unfold fDigit pureDigit
  rw [← eAdd_add, ← eAdd_add]
  congr 1
  push_cast
  field_simp
  ring

lemma s_pair (x : ℝ) :
    s (x/2) ^ 2 + s ((1+x)/2) ^ 2 = 1 ∧
    s x = 2 * s (x/2) * s ((1+x)/2) := by
  unfold s
  rw [show Real.pi * ((1+x)/2) = Real.pi * (x/2) + Real.pi/2 by ring,
    Real.sin_add_pi_div_two, sq_abs, sq_abs]
  refine ⟨Real.sin_sq_add_cos_sq _, ?_⟩
  conv_lhs => rw [show Real.pi * x = 2*(Real.pi*(x/2)) by ring, Real.sin_two_mul]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma transfer (x : ℝ) :
    ∑ d ∈ range 2, s ((d+x)/2) * (1 + 5/16*s ((d+x)/2)) ≤
      4/3 * (1 + 5/16*s x) := by
  rw [sum_range_succ, sum_range_one, Nat.cast_one, Nat.cast_zero, zero_add]
  obtain ⟨h,g⟩ := s_pair x
  nlinarith only [h,g,sq_nonneg (s (x/2) + s ((1+x)/2) - 6/5)]

lemma L1_aux (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (2^n), F n (k+x) ≤ (4/3:ℝ)^n * (1 + 5/16*s x) := by
  induction n generalizing x with
  | zero => simp [F,fHatR_zero,s, abs_nonneg]
  | succ n ih =>
    rw [pow_succ, sum_range_mul, sum_comm]
    calc
      _ ≤ ∑ d ∈ range 2, s ((d+x)/2) * ((4/3:ℝ)^n * (1 + 5/16*s ((d+x)/2))) := by
        refine sum_le_sum fun d _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ((d+x)/2)) (abs_nonneg _))
        rw [mul_sum]
        refine sum_le_sum fun k _ => le_of_eq ?_
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc, Nat.add_comm n 1]
        have hh := F_split 1 n k (d+x)
        rw [pow_one, Fs 0, show F 0 (↑d+x) = 1 by simp [F,fHatR_zero], one_mul, pow_one] at hh
        exact hh
      _ = (4/3:ℝ)^n * ∑ d ∈ range 2, s ((d+x)/2) * (1 + 5/16*s ((d+x)/2)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (transfer x) (by positivity)

lemma L1 (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (2^n), F n (k+x) ≤ 2 * ((2^n : ℕ):ℝ) ^ ((1 - (1:ℝ)/6) / 2) := by
  have h : (4/3:ℝ) ≤ (2:ℝ) ^ ((1 - (1:ℝ)/6) / 2) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [← Real.rpow_natCast ((2:ℝ) ^ _) 12, ← Real.rpow_mul (by norm_num),
      show ((1-(1:ℝ)/6)/2) * ↑(12:ℕ) = ↑(5:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hn := pow_le_pow_left₀ (by norm_num) h n
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine (L1_aux n x).trans ?_
  rw [mul_comm (2:ℝ), ← Real.rpow_natCast (2:ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm (n:ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact mul_le_mul hn (by unfold s; linarith [Real.abs_sin_le_one (Real.pi*x)]) (by unfold s; positivity) (by positivity)

end
end UniformTM
