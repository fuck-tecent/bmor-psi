import Conjectures.Goldbach.Anon16Fermat5p19.ArchEstimate

namespace Fermat519.Analytic
open Real Filter Set MeasureTheory
open scoped Topology
open Fermat519.Strip

private theorem exp_decay_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-x)) x := by
  simpa using ((hasDerivAt_id x).neg.exp)

private theorem g_limit : Tendsto (fun x : ℝ => log (1+exp (-x))) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds.add tendsto_exp_neg_atTop_nhds_zero).log
    (show (1:ℝ)+0 ≠ 0 by norm_num)

private theorem f_limit : Tendsto (fun x : ℝ => (1+exp (-x))⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds.add tendsto_exp_neg_atTop_nhds_zero).inv₀
    (show (1:ℝ)+0 ≠ 0 by norm_num)

private theorem log_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ => log (1+exp (-u))) (-logistic x) x := by
  simpa [logistic, neg_div] using
    ((exp_decay_deriv x).const_add 1).log (show 1+exp (-x) ≠ 0 by positivity)

private theorem inv_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1+exp (-u))⁻¹) (logisticSq x) x := by
  simpa [logisticSq, Pi.inv_def] using
    ((exp_decay_deriv x).const_add 1).inv (show 1+exp (-x) ≠ 0 by positivity)

theorem logistic_int :
    Integrable logistic posMeasure ∧ (∫ x, logistic x ∂posMeasure) = log 2 := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun u : ℝ => -log (1+exp (-u))) (logistic x) x :=
    fun x _ => by simpa [Pi.neg_def] using (log_deriv x).neg
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ logistic x := fun x _ => by unfold logistic; positivity
  have ht : Tendsto (fun x : ℝ => -log (1+exp (-x))) atTop (𝓝 0) := by simpa using g_limit.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]; norm_num⟩

theorem logisticSq_int :
    Integrable logisticSq posMeasure ∧ (∫ x, logisticSq x ∂posMeasure) = 1/2 := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun u : ℝ => (1+exp (-u))⁻¹) (logisticSq x) x :=
    fun x _ => inv_deriv x
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ logisticSq x := fun x _ => by unfold logisticSq; positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn f_limit, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn f_limit]; norm_num⟩

theorem logisticSq_moment :
    Integrable (fun x => x*logisticSq x) posMeasure ∧
        (∫ x, x*logisticSq x ∂posMeasure) = log 2 := by
  let F : ℝ → ℝ := fun u => -u*logistic u-log (1+exp (-u))
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt F (x*logisticSq x) x := by
    intro x _
    have hlog : HasDerivAt logistic (-logisticSq x) x := by
      have h := (inv_deriv x).const_sub 1
      convert h using 1
      funext u
      unfold logistic
      field_simp
      ring
    have h := (((hasDerivAt_id x).neg.mul hlog).sub (log_deriv x))
    convert h using 1
    · funext u; simp [F]
    · simp
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ x*logisticSq x :=
    fun x hx => mul_nonneg (le_of_lt hx) (by unfold logisticSq; positivity)
  have hout : Tendsto (fun x : ℝ => (-x*exp (-x))*(1+exp (-x))⁻¹) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => -x*exp (-x)) atTop (𝓝 0) := by
      simpa [neg_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    simpa using hh.mul f_limit
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F, logistic, div_eq_mul_inv, mul_assoc] using hout.sub g_limit
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]; norm_num [F]⟩

theorem exp_error_int :
    Integrable (fun x : ℝ => 10*(1+x)*exp (-x)) posMeasure ∧
      (∫ x : ℝ, 10*(1+x)*exp (-x) ∂posMeasure) = 20 := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun u : ℝ => -10*(2+u)*exp (-u))
      (10*(1+x)*exp (-x)) x := by
    intro x _
    convert (((hasDerivAt_id x).const_add 2).const_mul (-10)).mul (exp_decay_deriv x) using 1
    · funext u; simp [add_comm]
    · simp; ring
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ 10*(1+x)*exp (-x) := by
    intro x hx
    exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (le_of_lt hx)))
      (exp_pos _).le
  have ht : Tendsto (fun u : ℝ => -10*(2+u)*exp (-u)) atTop (𝓝 0) := by
    have ht := (tendsto_exp_neg_atTop_nhds_zero.const_mul 2).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    convert (ht.const_mul (-10 : ℝ)) using 1
    · funext u; simp; ring
    · norm_num
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]; norm_num⟩

end Fermat519.Analytic
