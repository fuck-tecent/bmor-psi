import Conjectures.Goldbach.Ogp12SieveShift.SsSNumeric

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset
noncomputable section

/- A scaled harmonic-number upper sum computed by integer division. -/
def ssHarm : ℕ → ℕ
  | 0 => 0
  | n+1 => ssHarm n + (100000000/(n+1) + 1)

lemma ss_harm (n : ℕ) : 100000000 * (harmonic n : ℝ) ≤ (ssHarm n : ℝ) := by
  induction n with
  | zero => simp [ssHarm]
  | succ n h =>
    rw [ssHarm, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add, Nat.cast_add (ssHarm n)]
    refine add_le_add h ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (show 0 < n+1 by omega)).mp
      (Nat.lt_succ_self (100000000/(n+1)))).le

set_option maxRecDepth 4096 in
lemma ss_gamma : Real.eulerMascheroniConstant < 0.5792 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  rw [Real.eulerMascheroniSeq', ite_eq_right (by decide), show ((256:ℕ):ℝ) = (2:ℝ)^8 by norm_num,
    Real.log_pow] at h
  have h1 := ss_harm 256
  rw [show ssHarm 256 = 612434631 by decide] at h1
  push_cast at h h1
  linarith only [h,h1,Real.log_two_gt_d9]

theorem ss_exp_neg_gamma : (0.560:ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) := by
  have h : (0.11394:ℝ) ≤ Real.log 2 + -Real.eulerMascheroniConstant := by
    linarith only [Real.log_two_gt_d9,ss_gamma]
  have h' := (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.11394) 3).trans
    (Real.exp_le_exp.mpr h)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h'
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

/- A polynomial upper primitive after centering [0.102,0.289] on [-1,1]. -/
def ssLateP : List ℤ :=
  [0, 575804088, -325367847, 60209643, -32953938, 9447939, -4681668, 1646018,
    -771971, 302471, -138243, 57560, -26046, 11238]

def ssLateX (t : ℝ) := (2000*t-391)/187

def ssLateD (t : ℝ) := ssEval (ssDer ssLateP) (ssLateX t) * (2000/187)

def ssLateW (t : ℝ) := (1-t/0.289)/(t*(1/2-2/56-t))

set_option maxHeartbeats 800000 in
lemma ss_late_bound (t : ℝ) (ht : t ∈ Set.Icc (0.102:ℝ) 0.289) :
    1000000000 * ssLateW t ≤ ssLateD t := by
  have hx : |ssLateX t| ≤ 1 := by
    unfold ssLateX
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2]
  have h := ss_margin (ssSubP
      (ssMul (578*391) (578*187) (ssMul 3763 (-1309) (ssDer ssLateP)))
      [489566000000000000,-489566000000000000]) hx (by decide)
  rw [ss_eval_sub, ss_eval_mul, ss_eval_mul, ssEval, ssEval, ssEval,
    mul_zero, add_zero, sub_nonneg] at h
  push_cast at h
  rw [ssLateW, ssLateD, ← mul_div_assoc, div_le_iff₀ (mul_pos
    (show 0 < t by linarith only [ht.1]) (show 0 < 1/2-2/56-t by linarith only [ht.2])),
    show t/0.289 = 1000*t/289 by ring]
  unfold ssLateX at h ⊢
  linear_combination (1/(187*14000*578)) * h

set_option maxHeartbeats 800000 in
theorem ss_late_integral :
    (∫ t in (0.102:ℝ)..0.289, (1-t/0.289)/(t*(1/2-2/56-t))) ≤ 1.295 := by
  change (∫ t in (0.102:ℝ)..0.289, ssLateW t) ≤ _
  have hd (t : ℝ) : HasDerivAt (fun x => ssEval ssLateP (ssLateX x)) (ssLateD t) t := by
    have hx : HasDerivAt ssLateX (2000/187) t := by
      have h := (((hasDerivAt_id' t).const_mul 2000).sub_const 391).div_const 187
      rw [mul_one] at h
      exact h
    exact (ss_eval_der ssLateP (ssLateX t)).comp t hx
  have hi : IntervalIntegrable ssLateD MeasureTheory.volume 0.102 0.289 :=
    (((ss_eval_cont (ssDer ssLateP)).comp
      (show Continuous ssLateX by unfold ssLateX; fun_prop)).mul continuous_const).intervalIntegrable _ _
  have hw : IntervalIntegrable ssLateW MeasureTheory.volume 0.102 0.289 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    refine ContinuousOn.div (show ContinuousOn (fun t : ℝ => 1-t/0.289) (Set.Icc 0.102 0.289) by fun_prop)
      (show ContinuousOn (fun t : ℝ => t*(1/2-2/56-t)) (Set.Icc 0.102 0.289) by fun_prop) ?_
    intro t ht
    exact (mul_pos (show 0 < t by linarith only [ht.1])
      (show 0 < 1/2-2/56-t by linarith only [ht.2])).ne'
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 1000000000)).mp
  rw [← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.integral_mono_on (by norm_num) (hw.const_mul _) hi ss_late_bound).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  norm_num [ssEval, ssLateP, ssLateX]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
