import Mathlib
open Real Set MeasureTheory Filter
set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel : (by
  classical
  exact
    let K := fun (u t : ℝ) =>
      (1-Real.exp (-u*t))*t^(-3/2 : ℝ)
    ∀ u : ℝ, 0 ≤ u →
      MeasureTheory.IntegrableOn (K u) (Set.Ioi (0 : ℝ)) ∧
      (∫ t : ℝ in Set.Ioi (0 : ℝ), K u t) =
        2*Real.sqrt Real.pi*Real.sqrt u) := by
  intro K u hu
  let μ := volume.restrict (Ioc 0 u)
  let ν := volume.restrict (Ioi (0:ℝ))
  let F := fun s t : ℝ=>t^(-(1/2):ℝ)*exp (-(s*t))
  have hI (s:ℝ) (hs:0 < s) : (∫ t,F s t ∂ν)=sqrt π * s^(-(1/2):ℝ) := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<1/2) hs
    rw [show (1/2:ℝ)-1= -(1/2) by norm_num,Gamma_one_half_eq,one_div s,inv_rpow hs.le,←rpow_neg hs.le] at h
    simpa only [F,ν,mul_comm] using h
  have houter : Integrable (fun s:ℝ=>sqrt π*s^(-(1/2):ℝ)) μ :=
    ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=u) (by norm_num : (-1:ℝ) < -(1/2))).1.const_mul _)
  have hm : Measurable (Function.uncurry F) := by dsimp only [F,Function.uncurry];fun_prop
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 u) measurableSet_Ioc] with s hs
      have H := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < -(1/2))
        (by norm_num : (0:ℝ)<1) hs.1
      simpa [IntegrableOn,F,ν,mul_comm,neg_mul] using H
    · refine houter.congr ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 u) measurableSet_Ioc] with s hs
      rw [←hI s hs.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      exact (Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)).symm
  have hswap (t:ℝ) (ht : 0 < t) : (∫ s,F s t ∂μ)=K u t := by
    change (∫ s in Ioc 0 u, t^(-(1/2):ℝ)*exp (-(s*t)))=_
    rw [←intervalIntegral.integral_of_le hu,intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_mul_right (a:=(0:ℝ)) (b:=u) exp (neg_ne_zero.mpr ht.ne')
    simp only [zero_mul,integral_exp,smul_eq_mul,mul_neg,neg_zero,exp_zero] at h
    rw [h]
    have hpow : t^(-3/2:ℝ)=t^(-(1/2):ℝ)/t := by
      rw [show (-3/2:ℝ)= -(1/2)-1 by norm_num,rpow_sub_one ht.ne']
    dsimp only [K];rw [hpow];ring
  have ha : (fun t=>∫ s,F s t ∂μ) =ᵐ[ν] K u := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact hswap t ht
  refine ⟨hint.integral_prod_right.congr ha,?_⟩
  calc
    _ = ∫ t,(∫ s,F s t ∂μ) ∂ν := (integral_congr_ae ha).symm
    _ = ∫ s,(∫ t,F s t ∂ν) ∂μ := (integral_integral_swap hint).symm
    _ = ∫ s,sqrt π*s^(-(1/2):ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 u) measurableSet_Ioc] with s hs
      exact hI s hs.1
    _ = _ := by
      dsimp only [μ]
      rw [←intervalIntegral.integral_of_le hu,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num)),
        show (-(1/2):ℝ)+1=1/2 by norm_num,zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),←sqrt_eq_rpow u]
      ring