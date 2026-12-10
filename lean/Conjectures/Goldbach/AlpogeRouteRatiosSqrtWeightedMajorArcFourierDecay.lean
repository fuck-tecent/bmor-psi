import Mathlib
open Real MeasureTheory Set
set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcFourierDecay : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ => ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ)*e (b*u)
    Continuous V ∧
    (∀ b : ℝ, ‖V b‖ ≤ 2*Real.sqrt 2) ∧
    (∀ b : ℝ, b ≠ 0 → ‖V b‖ ≤ 1/|b|)) := by
  intro e V
  have hn (x:ℝ) : ‖e x‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hcon : Continuous V := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp only [Function.uncurry,e];fun_prop
  refine ⟨hcon,?_,?_⟩
  · intro b
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=2) (C:=sqrt 2)
      (f:=fun u:ℝ=>(sqrt u:ℂ)*e (b*u)) (by
        intro u hu
        rw [uIoc_of_le (by norm_num)] at hu
        rw [norm_mul,hn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
        exact sqrt_le_sqrt hu.2)
    simpa [V,mul_comm] using h
  intro b hb
  let R := sqrt 2
  let z : ℂ := ((2*π*b:ℝ):ℂ)*Complex.I
  let g := fun t:ℝ=>Complex.exp (z*((t^2:ℝ):ℂ))
  have hgEq (t:ℝ) : g t=e (b*t^2) := by dsimp only [g,e,z];congr 1;push_cast;ring
  have hR : 0 ≤ R := sqrt_nonneg _
  have hR2 : R^2=2 := sq_sqrt (by norm_num)
  have hnG t : ‖g t‖=1 := (congrArg (‖·‖) (hgEq t)).trans (hn _)
  have hs (t:ℝ) : HasDerivAt (fun u:ℝ=>u^2) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t)
  let v := fun t:ℝ => (sqrt t:ℂ)*e (b*t)
  have hv : Continuous v := by dsimp only [v,e];fun_prop
  have sub := intervalIntegral.integral_deriv_smul_comp (a:=(0:ℝ)) (b:=R) (g:=v)
    (fun t _=>hs t) (by fun_prop) hv
  change (∫ t in (0:ℝ)..R, (2*t) • v (t^2))=∫ x in (0:ℝ)^2..R^2,v x at sub
  rw [zero_pow (by decide),hR2] at sub
  change (∫ t in (0:ℝ)..R, (2*t) • v (t^2))=V b at sub
  let dg := fun t:ℝ => z*((2*t:ℝ):ℂ)*g t
  have hd (t:ℝ) : HasDerivAt g (dg t) t := by
    simpa only [dg,g,mul_comm,mul_left_comm,mul_assoc] using (((hs t).ofReal_comp.const_mul z).cexp)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(0:ℝ)) (b:=R)
    (u:=fun t:ℝ=>(t:ℂ)) (u':=fun _=>1) (v:=g) (v':=dg)
    (fun t _=>by simpa using (hasDerivAt_id t).ofReal_comp) (fun t _=>hd t)
    (continuous_const.intervalIntegrable ..)
    ((by dsimp only [dg,g];fun_prop : Continuous dg).intervalIntegrable ..)
  have hzV : z*V b=(R:ℂ)*g R-∫ t in (0:ℝ)..R,g t := by
    calc
      _ = ∫ t in (0:ℝ)..R, z*((2*t) • v (t^2)) := by rw [intervalIntegral.integral_const_mul,sub]
      _ = ∫ t in (0:ℝ)..R, (t:ℂ)*dg t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hR] at ht
        dsimp only
        simp only [v,sqrt_sq ht.1,Complex.real_smul,dg,←hgEq]
        ring
      _ = _ := by simpa using ibp
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=R) (f:=g)
    (fun t _=>(hnG t).le)
  rw [sub_zero,abs_of_nonneg hR,one_mul] at hI
  have hmain := calc
    ‖z‖*‖V b‖ = ‖z*V b‖ := (norm_mul ..).symm
    _ = _ := congrArg (‖·‖) hzV
    _ ≤ ‖(R:ℂ)*g R‖+‖∫ t in (0:ℝ)..R,g t‖ := norm_sub_le .. 
    _ ≤ 2*R := by rw [norm_mul,hnG,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR];linarith only [hI]
  have hz : ‖z‖=2*π*|b| := by
    dsimp only [z];rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  have hRπ : R ≤ π := by nlinarith only [hR2,hR,pi_gt_three]
  rw [hz] at hmain
  apply (le_div_iff₀ (abs_pos.mpr hb)).mpr
  apply le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*π)
  linarith only [hmain,hRπ]