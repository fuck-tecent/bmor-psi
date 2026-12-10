import Mathlib
open MeasureTheory Set
namespace CountTransfer
noncomputable section
-- Adapted from AlpogeRouteRatiosSqrtConcentratedSignedZeroStieltjes.lean.
private theorem summation {a b : ℝ} (hab : a≤b) (G : Finset ℝ) (m : ℝ → ℝ) (x : ℝ → ℝ)
    (hG : ∀ γ ∈ G, x γ ∈ Icc a b) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    let d := fun t => ∑ γ ∈ G, if x γ ≤ t then m γ else 0
    (∑ γ ∈ G, (m γ:ℂ)*f (x γ)) =
      (d b:ℂ)*f b - ∫ t in a..b, (d t:ℂ)*deriv f t := by
  classical
  intro d
  let term := fun γ => (Ici (x γ)).indicator (fun t => (m γ:ℂ)*deriv f t)
  have hi (γ l r : ℝ) (hlr : l≤r) : IntervalIntegrable (term γ) volume l r := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
    exact ((continuous_const.mul hf.continuous_deriv_one).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Ici
  have atom (γ : ℝ) (hg : x γ ∈ Icc a b) :
      (∫ t in a..b, term γ t) = (m γ:ℂ)*(f b-f (x γ)) := by
    have left : (∫ t in a..x γ, term γ t) = ∫ _ in a..x γ, (0:ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le hg.1 (fun t ht =>
        Set.indicator_of_notMem (not_le.mpr ht.2) _)
    have right : (∫ t in x γ..b, term γ t) = ∫ t in x γ..b, (m γ:ℂ)*deriv f t :=
      intervalIntegral.integral_congr_Ioo_of_le hg.2 (fun t ht =>
        Set.indicator_of_mem ht.1.le _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi γ a (x γ) hg.1) (hi γ (x γ) b hg.2),
      left,right,intervalIntegral.integral_zero,zero_add,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun t _ => (hf.differentiable (by norm_num)) t)
        (hf.continuous_deriv_one.intervalIntegrable ..)]
  have terms (t : ℝ) : (d t:ℂ)*deriv f t = ∑ γ ∈ G, term γ t := by
    simp only [d,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro γ _
    by_cases h : x γ≤t <;> simp [term,Set.indicator,Set.mem_Ici,h]
  simp_rw [terms]
  rw [intervalIntegral.integral_finsetSum (fun γ _ => hi γ a b hab)]
  have edge : (d b:ℂ) = ∑ γ ∈ G, (m γ:ℂ) := by
    simp only [d,Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun γ h => by simp [(hG γ h).2])
  rw [edge,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ h
  rw [atom γ (hG γ h)]
  ring
theorem abel {R : ℝ} (hR : 0 ≤ R) (S : Finset ℝ) (x w : ℝ → ℝ)
    (hx : ∀ i ∈ S, x i ∈ Icc 0 R) (F : ℝ → ℂ) (hf : ContDiff ℝ 1 F)
    (cap rate : ℝ → ℝ) (hr : Measurable rate)
    (htop : ∃ K : ℝ, ∀ t, rate t ≤ K)
    (hb : ‖F R‖ ≤ cap R) (hd : ∀ t, ‖deriv F t‖ ≤ rate t) :
    ‖∑ i ∈ S, (w i : ℂ) * F (x i)‖ ≤
      |∑ i ∈ S, if x i ≤ R then w i else 0| * cap R +
      ∫ t in (0:ℝ)..R, |∑ i ∈ S, if x i ≤ t then w i else 0| * rate t := by
  classical
  obtain ⟨L, hL⟩ := htop
  let d := fun t => ∑ i ∈ S, if x i ≤ t then w i else 0
  have eqn : (∑ i ∈ S, (w i:ℂ)*F (x i)) =
      (d R:ℂ)*F R - ∫ t in (0:ℝ)..R, (d t:ℂ)*deriv F t :=
    summation hR S w x hx F hf
  have hdm : Measurable d := by
    have hs (i : ℝ) : Measurable (fun t => if x i ≤ t then w i else 0) :=
      Measurable.ite (measurableSet_Ici (a:=x i)) measurable_const measurable_const
    exact Finset.measurable_sum S (fun i _ => hs i)
  let K : ℝ := ∑ i ∈ S, |w i|
  have hdK (t : ℝ) : |d t|≤K := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases h : x i≤t <;> simp [h]
  have hp (t : ℝ) : 0≤rate t := (norm_nonneg _).trans (hd t)
  have hi : IntervalIntegrable (fun t => |d t| *rate t) volume (0:ℝ) R := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
    apply ((continuous_const (y:=K*L)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
      (hdm.abs.mul hr).aestronglyMeasurable
    filter_upwards with t
    change ‖|d t| * rate t‖ ≤ K*L
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp t))]
    exact mul_le_mul (hdK t) (hL t) (hp t) ((abs_nonneg _).trans (hdK t))
  have hpoint (t : ℝ) : ‖(d t:ℂ)*deriv F t‖ ≤ |d t| *rate t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd t) (abs_nonneg _)
  have hnorm : IntervalIntegrable (fun t => ‖(d t:ℂ)*deriv F t‖) volume (0:ℝ) R := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hi).mono' (by
      have hcont := hf.continuous_deriv_one
      fun_prop)
    filter_upwards with t
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hpoint t
  rw [eqn]
  apply (norm_sub_le _ _).trans
  exact add_le_add (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
                       exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    ((intervalIntegral.norm_integral_le_integral_norm hR).trans
      (intervalIntegral.integral_mono_on hR hnorm hi (fun t _ => hpoint t)))
end
end CountTransfer
