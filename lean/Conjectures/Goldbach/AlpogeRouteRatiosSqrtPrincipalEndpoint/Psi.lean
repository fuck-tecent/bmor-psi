import Mathlib

namespace SqrtPrincipalEndpoint

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem finite_lcm : ∀ n : Fin 74, Nat.lcmUpto n.val ≤ 4^n.val := by decide

private theorem psi_small {x : ℝ} (hx : 0 ≤ x) (ht : x < 73.2) :
    |Chebyshev.psi x-x| ≤ 9*Real.sqrt x := by
  have hn : ⌊x⌋₊ < 74 := (Nat.floor_lt hx).2 (by norm_num at *; linarith)
  have h : (Nat.lcmUpto ⌊x⌋₊ : ℝ) ≤ (4:ℝ)^⌊x⌋₊ := by exact_mod_cast finite_lcm ⟨_,hn⟩
  have hlog := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos ⌊x⌋₊) h
  rw [Real.log_pow] at hlog
  have h4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hψ : Chebyshev.psi x ≤ 2*x := by
    rw [Chebyshev.psi_eq_psi_coe_floor,Chebyshev.psi_eq_log_lcmUpto]
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊),Nat.floor_le hx]
  have hs : Real.sqrt x ≤ 9 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  have hroot := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
  rw [Real.mul_self_sqrt hx] at hroot
  exact abs_le.mpr ⟨by linarith [Chebyshev.psi_nonneg x],by linarith⟩

theorem psi_envelope
    (hS : ∀ x : ℝ, 73.2 ≤ x → |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)-x|
      ≤ Real.sqrt x*(Real.log x)^2/(8*Real.pi))
    {x : ℝ} (hx : 0 ≤ x) :
    |Chebyshev.psi x-x| ≤ (9+Real.log (1+x)^2/(8*Real.pi))*Real.sqrt x := by
  by_cases ht : x < 73.2
  · exact (psi_small hx ht).trans (by
      nlinarith only [mul_nonneg (show 0 ≤ Real.log (1+x)^2/(8*Real.pi) by positivity) (Real.sqrt_nonneg x)])
  have heq : Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi]
    congr 1
  rw [heq]
  apply (hS x (le_of_not_gt ht)).trans
  have hlog := Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ 1+x)
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) hlog 2
  have hright := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8*Real.pi)) (Real.sqrt_nonneg x)
  calc
    _ = Real.log x^2/(8*Real.pi)*Real.sqrt x := by ring
    _ ≤ _ := hright
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)
end SqrtPrincipalEndpoint
