import Conjectures.Tfc.Tf086SmoothTests.Angular
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open Tf086LocalProof.TF086compact
noncomputable section
namespace Tf086Main

def factor (hr : ℝ → ℝ) (r s : ℝ) : ℝ :=
  (r^(3/2:ℝ) * hr r - s^(3/2:ℝ) * hr s)^2 / (r^(3/2:ℝ) * s^(3/2:ℝ))

theorem factor_expand (hr : ℝ → ℝ) (r s : ℝ) (hrp : 0 < r) (hsp : 0 < s) :
    factor hr r s = (r/s)^(3/2:ℝ) * hr r ^ 2 + (s/r)^(3/2:ℝ) * hr s ^ 2 -
      2 * hr r * hr s := by
  rw [factor, Real.div_rpow hrp.le hsp.le, Real.div_rpow hsp.le hrp.le]
  have hr' := Real.rpow_pos_of_pos hrp (3/2:ℝ)
  have hs' := Real.rpow_pos_of_pos hsp (3/2:ℝ)
  field_simp
  ring

private theorem shell_K_le (t u : ℝ) (h : u ≤ t) :
    K (t-u) = Real.exp (3/2*t) * Real.exp (3/2*u) * shell (Real.exp t) (Real.exp u) := by
  have hu := Real.exp_le_exp.mpr h
  have hsq : 0 ≤ Real.exp t ^ 2 - Real.exp u ^ 2 := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos _).le hu _)
  rw [K, abs_of_nonneg (sub_nonneg.mpr h), shell, max_eq_left hu, abs_of_nonneg hsq,
    ← mul_div_assoc, mul_one]
  conv_rhs => rw [← div_div_div_cancel_right₀ (pow_ne_zero 3 (Real.exp_pos t).ne')]
  congr 1
  · rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    norm_num
    ring
  · rw [show -2*(t-u) = (2:ℕ)*u - (2:ℕ)*t by norm_num;ring, Real.exp_sub,
      Real.exp_nat_mul, Real.exp_nat_mul]
    field_simp

theorem shell_K (t u : ℝ) :
    K (t-u) = Real.exp (3/2*t) * Real.exp (3/2*u) * shell (Real.exp t) (Real.exp u) := by
  rcases le_total u t with h|h
  · exact shell_K_le t u h
  · rw [show K (t-u) = K (u-t) by simp only [K, abs_sub_comm t u],shell_K_le u t h]
    rw [mul_comm (Real.exp (3/2*u)) _, shell, shell, max_comm, abs_sub_comm]

theorem factor_energy (hr : ℝ → ℝ) (t u : ℝ) :
    (4*Real.pi) * (Real.exp t)^3 * (Real.exp u)^3 * shell (Real.exp t) (Real.exp u) *
      factor hr (Real.exp t) (Real.exp u) = E (ampl hr) (t,u) := by
  have rt (v : ℝ) : Real.exp v ^ (3/2:ℝ) = Real.exp (3/2*v) := by
    rw [← Real.exp_mul, mul_comm v]
  have rc (v : ℝ) : Real.exp v ^ 3 = Real.exp (3/2*v)^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  simp only [E, factor, rt, rc, shell_K, ampl]
  conv_rhs => rw [mul_assoc]
  rw [← sq (Real.sqrt (4 * Real.pi) * Real.exp (3/2*t) * hr (Real.exp t) -
    Real.sqrt (4 * Real.pi) * Real.exp (3/2*u) * hr (Real.exp u))]
  simp only [mul_assoc (Real.sqrt (4 * Real.pi)), ← mul_sub, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.pi)]
  field_simp

end Tf086Main
