import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailStep

/- SPDX-License-Identifier: Apache-2.0
   The geometric estimate for repeated odd stages. -/

open Set MeasureTheory
noncomputable section
namespace WuChen.Tail

variable {r C v : ℝ} {f : ℝ → ℝ}

def shell (w : ℝ) : ℝ := (w ^ 2 - 4) / (2 * (w - 1))

theorem shell_cont : ContinuousOn shell (Ici 2) := by
  unfold shell
  have h₁ : Continuous (fun w : ℝ => w ^ 2 - 4) := by fun_prop
  have h₂ : Continuous (fun w : ℝ => 2 * (w - 1)) := by fun_prop
  refine h₁.continuousOn.div h₂.continuousOn ?_
  intro x hx
  have : (2 : ℝ) ≤ x := hx
  linarith

theorem shell_nn (hw : 2 ≤ v) : 0 ≤ shell v := by
  exact div_nonneg (by nlinarith) (by linarith)

theorem shell_integral (hv : 3 ≤ v) :
    (∫ w in (2 : ℝ)..(v + 1), shell w) =
      (v ^ 2 + 4 * v - 5) / 4 - 3 / 2 * Real.log v := by
  have h : 1 ≤ v := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 v := by
    refine ContinuousOn.intervalIntegrable_of_Icc h ?_
    exact continuousOn_id.inv₀ (fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1))
  have hx : IntervalIntegrable (fun x : ℝ => x) volume 1 v :=
    continuous_id.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 1 v :=
    continuous_const.intervalIntegrable _ _
  calc
    _ = ∫ w in (2 : ℝ)..(v + 1), ((w - 1) + 2 - 3 * (w - 1)⁻¹) / 2 := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le (show (2 : ℝ) ≤ v + 1 by linarith)] at hw
      have hw' : 0 < w - 1 := by linarith [hw.1]
      unfold shell
      field_simp
      ring
    _ = ∫ w in (2 : ℝ) - 1..(v + 1) - 1, (w + 2 - 3 * w⁻¹) / 2 :=
      intervalIntegral.integral_comp_sub_right (fun w : ℝ => (w + 2 - 3 * w⁻¹) / 2) 1
    _ = _ := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, add_sub_cancel_right]
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (hx.add hc) (hi.const_mul 3),
        intervalIntegral.integral_add hx hc, integral_id,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le h), div_one, smul_eq_mul]
      ring

theorem shell_major (hv : 3 ≤ v) :
    (∫ w in (2 : ℝ)..(v + 1), shell w) ≤ 5 / 8 * (v - 1) ^ 2 := by
  rw [shell_integral hv]
  have hlog : 1 ≤ Real.log v :=
    (Real.le_log_iff_exp_le (by linarith : 0 < v)).2 (Real.exp_one_lt_three.le.trans hv)
  nlinarith [sq_nonneg (v - 3)]

theorem inner_major (hr : 0 ≤ r) (hf : Regular 3 f) (hC : 0 ≤ C)
    (h : ∀ w : ℝ, 3 ≤ w → f w ≤ C * (w - 1) ^ 2) (hv : 2 ≤ v) :
    step 3 r f v ≤ C * ((v ^ 2 - 4) / 2) := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 3 (v + 1) :=
    continuous_id.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 3 (v + 1) :=
    continuous_const.intervalIntegrable _ _
  calc
    _ ≤ ∫ x in (3 : ℝ)..(v + 1), C * (x - 1) := by
      refine step_bound (by norm_num) hr hf.cont (by linarith) ((hi.sub hc).const_mul C) ?_
      intro x hx
      refine (h x hx.1).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr)
        (mul_nonneg hC (by linarith [hx.1]))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hc,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring

theorem pair_major (hr : 0 ≤ r) (hf : Regular 3 f) (hC : 0 ≤ C)
    (h : ∀ w : ℝ, 3 ≤ w → f w ≤ C * (w - 1) ^ 2) (hv : 3 ≤ v) :
    step 2 r (step 3 r f) v ≤ (C * (5 / 8)) * (v - 1) ^ 2 := by
  have hv' : 2 ≤ v + 1 := by linarith
  have hs : IntervalIntegrable shell volume 2 (v + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hv' (shell_cont.mono fun _ hx => hx.1)
  calc
    _ ≤ ∫ w in (2 : ℝ)..(v + 1), C * shell w := by
      refine step_bound le_rfl hr (step_cont (by norm_num) hr hf.cont (by norm_num))
        hv' (hs.const_mul C) ?_
      intro x hx
      refine (inner_major hr hf hC h hx.1).trans ?_
      have hx' : 0 < x - 1 := by linarith [hx.1]
      have heq : C * ((x ^ 2 - 4) / 2) = C * shell x * (x - 1) := by
        unfold shell
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr)
        (mul_nonneg hC (shell_nn hx.1))
    _ ≤ C * (5 / 8 * (v - 1) ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (shell_major hv) hC
    _ = _ := (mul_assoc ..).symm

theorem odd_major (hr : 0 ≤ r) (hf : Regular 2 f)
    (h : ∀ w : ℝ, 2 ≤ w → f w ≤ w - 1) (n : ℕ) (hv : 3 ≤ v) :
    odd r f n v ≤ ((5 / 8 : ℝ) ^ n / 2) * (v - 1) ^ 2 := by
  induction n generalizing v with
  | zero =>
    calc
      _ ≤ ∫ _ in (2 : ℝ)..(v + 1), (1 : ℝ) := by
        refine step_bound le_rfl hr hf.cont (by linarith)
          (continuous_const.intervalIntegrable _ _) ?_
        intro w hw
        rw [one_mul]
        exact (h w hw.1).trans (le_add_of_nonneg_right hr)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, pow_zero]
        nlinarith
  | succ n ih =>
    have hh := pair_major hr (odd_regular hr hf n) (C := (5 / 8 : ℝ) ^ n / 2)
      (by positivity) (fun w hw => ih hw) hv
    rw [pow_succ, mul_div_right_comm]
    exact hh

theorem odd_tail_shift (hr : 0 ≤ r) (hf : Regular 2 f)
    (h : ∀ w : ℝ, 2 ≤ w → f w ≤ w - 1) (L : ℕ) (s : Finset ℕ) (hv : 3 ≤ v) :
    ∑ n ∈ s, odd r f (L + n) v ≤ (4 / 3 : ℝ) * (5 / 8 : ℝ) ^ L * (v - 1) ^ 2 := by
  have hg : (∑ n ∈ s, (5 / 8 : ℝ) ^ n) ≤ (1 - 5 / 8 : ℝ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num)]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 8)
      (by norm_num)).sum_le_tsum s (fun i _ => pow_nonneg (by norm_num) i)
  calc
    _ ≤ ∑ n ∈ s, ((5 / 8 : ℝ) ^ L / 2 * (v - 1) ^ 2) * (5 / 8 : ℝ) ^ n := by
      refine Finset.sum_le_sum fun n _ => (odd_major hr hf h (L + n) hv).trans_eq ?_
      rw [pow_add]
      ring
    _ ≤ ((5 / 8 : ℝ) ^ L / 2 * (v - 1) ^ 2) * (1 - 5 / 8 : ℝ)⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

theorem odd_tail_sum (hr : 0 ≤ r) (hf : Regular 2 f)
    (h : ∀ w : ℝ, 2 ≤ w → f w ≤ w - 1) (L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, L ≤ n) (hv : 3 ≤ v) :
    ∑ n ∈ s, odd r f n v ≤ (4 / 3 : ℝ) * (5 / 8 : ℝ) ^ L * (v - 1) ^ 2 := by
  have hi : Set.InjOn (fun n : ℕ => n - L) ↑s := by
    intro i hi j hj he
    have hi' := hs i hi
    have hj' := hs j hj
    dsimp at he
    omega
  have hh := odd_tail_shift hr hf h L (s.image fun n => n - L) hv
  rw [Finset.sum_image hi] at hh
  exact le_trans (Finset.sum_le_sum fun n hn =>
    le_of_eq (congrArg (fun q => odd r f q v) (Nat.add_sub_of_le (hs n hn)).symm)) hh

end WuChen.Tail
