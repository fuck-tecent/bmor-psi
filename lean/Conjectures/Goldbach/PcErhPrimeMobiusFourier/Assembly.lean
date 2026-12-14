import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Mask

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic
namespace PCFourier

def cutoff (b h : ℕ) := b ^ ⌈(985:ℝ) * h / 1000⌉₊

def residual (X Z n : ℕ) :=
  if Z ≤ n ∧ n < X then pw n - model (level X) n else 0

theorem cutoff_large {b h : ℕ} (hb : 100 ≤ b) (hh : 8 ≤ h) :
    1000 * (b^h).sqrt ≤ cutoff b h - 1 := by
  let m := ⌈(985:ℝ) * h / 1000⌉₊
  have h1 : (985:ℝ) * h / 1000 ≤ m := Nat.le_ceil _
  have h2 : (8:ℝ) ≤ h := by exact_mod_cast hh
  have h3 : (h:ℝ) + 4 ≤ (m:ℝ) * 2 := by linarith
  have h4 : h + 4 ≤ m * 2 := by exact_mod_cast h3
  have h5 : 1001^2 ≤ b^4 := by
    exact le_trans (by norm_num : 1001^2 ≤ (100:ℕ)^4) (Nat.pow_le_pow_left hb _)
  have h6 : (1001 * (b^h).sqrt)^2 ≤ (cutoff b h)^2 := by
    rw [mul_pow]
    calc
      _ ≤ b^4 * b^h := Nat.mul_le_mul h5 (Nat.sqrt_le' _)
      _ = b^(h+4) := by rw [mul_comm,pow_add]
      _ ≤ b^(m*2) := Nat.pow_le_pow_right (by omega) h4
      _ = _ := pow_mul b m 2
  have h7 := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) h6
  have h8 : 0 < (b^h).sqrt := Nat.sqrt_pos.mpr (pow_pos (by omega) _)
  omega

theorem ft_residual {X Z : ℕ} (hx : 1 ≤ X) (hz : 1 ≤ Z) (θ : ℝ) :
    ft X (residual X Z) θ =
      block pw θ (Z-1) (X-1) - block (model (level X)) θ (Z-1) (X-1) := by
  have hi : (range X).filter (fun n => Z ≤ n ∧ n < X) = Ioc (Z-1) (X-1) := by
    ext n
    rw [mem_filter,mem_range,mem_Ioc]
    omega
  unfold ft residual block
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,hi,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_comm (n:ℝ) θ]
  ring

def casesF (X Z b : ℕ) (F : ℕ → ℂ) : Prop :=
  F = residual X Z ∨ F = intF moebius ∨ F = intF liouville ∨
  F = mask b (intF moebius) ∨ F = mask b (intF liouville)

theorem unnormalized (grh : SingleN2sSelberg.GRHProp) (b : ℕ) (hb : 100 ≤ b) :
    ∃ C : ℝ, ∃ H : ℕ, 0 < C ∧ 2 ≤ H ∧ ∀ h : ℕ, H ≤ h →
      ∀ F : ℕ → ℂ, casesF (b^h) (cutoff b h) b F →
        ∀ θ : ℝ, ‖ft (b^h) F θ‖ ≤ C * budget (b^h) := by
  obtain ⟨C,hC,hp⟩ := prime_minus_model grh
  obtain ⟨D,N,hD,hN,hm⟩ := multiplicative_bound grh
  have : NeZero b := ⟨by omega⟩
  let W := ∑ j : ZMod b, ‖weight b j‖
  have hW : 0 ≤ W := sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨C+D+W*D,N,by positivity,by omega,?_⟩
  intro h hh F hF θ
  have hx : N ≤ b^h := by
    exact hh.trans ((Nat.lt_two_pow_self (n := h)).le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ b) h))
  have hx' := hN.trans hx
  have hz : 1 ≤ cutoff b h := pow_pos (by omega : 0 < b) _
  have hnn := budget_nonneg hx'
  have h₁ : C * budget (b^h) ≤ (C+D+W*D) * budget (b^h) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hnn
  have h₂ : D * budget (b^h) ≤ (C+D+W*D) * budget (b^h) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hnn
  have h₃ : W * (D * budget (b^h)) ≤ (C+D+W*D) * budget (b^h) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · rw [ft_residual (by omega) hz]
    exact (hp _ _ _ hx' (cutoff_large hb (by omega)) (Nat.sub_le _ 1) θ).trans h₁
  · exact (hm _ hx θ).1.trans h₂
  · exact (hm _ hx θ).2.trans h₂
  · exact (mask_le (b := b) (fun t => (hm _ hx t).1) θ).trans h₃
  · exact (mask_le (b := b) (fun t => (hm _ hx t).2) θ).trans h₃

theorem normalize {X : ℕ} (hx : 0 < X) {F : ℕ → ℂ} {θ C : ℝ}
    (h : ‖ft X F θ‖ ≤ C * budget X) :
    ‖(X:ℂ)⁻¹ * ft X F θ‖ ≤
      27*C * (X:ℝ) ^ (-(244 / 1000:ℝ)) * Real.log X ^ (3:ℝ) := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (X:ℝ)⁻¹)).trans_eq ?_
  rw [budget,scale,logs,sub_eq_add_neg,Real.rpow_add hx',Real.rpow_one,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  ring

theorem ee_spec (x : ℝ) : Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) = ee x := by
  unfold ee
  push_cast
  congr 1
  ring

end PCFourier
