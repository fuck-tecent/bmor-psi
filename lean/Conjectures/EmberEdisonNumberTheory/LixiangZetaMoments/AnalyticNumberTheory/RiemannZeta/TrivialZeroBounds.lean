import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.CenteredPartialFractions

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.TrivialZeroBounds (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem re_trivialZetaZero (n : ℕ) : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
  simp [trivialZetaZero,Complex.mul_re]

theorem one_le_norm_trivialZetaZero (n : ℕ) : 1 ≤ ‖trivialZetaZero n‖ := by
  have H := Complex.abs_re_le_norm (trivialZetaZero n)
  rw [re_trivialZetaZero,abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])] at H
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem exp_re_trivialZetaZero_le_half_pow (n : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    Real.exp ((trivialZetaZero n).re*v) ≤ (1/2:ℝ)^(n+1) := by
  have he : Real.exp (-2*v) ≤ 1/2 := by
    rw [show -2*v = -(2*v) by ring,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (2*v)])
  rw [re_trivialZetaZero,show -2*((n:ℝ)+1)*v = ((n+1:ℕ):ℝ)*(-2*v) by push_cast; ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _

end LixiangAnalyticNumberTheory.RiemannZeta
