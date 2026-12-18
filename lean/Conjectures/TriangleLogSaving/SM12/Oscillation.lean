import Mathlib

noncomputable section

namespace Mesh12

open Set MeasureTheory intervalIntegral Complex
open scoped Interval ComplexConjugate

private def oscillation (R x : ℝ) : ℂ :=
  Complex.exp (I * ((R * Real.cos x : ℝ) : ℂ))

private theorem continuous_oscillation (R : ℝ) : Continuous (oscillation R) := by
  unfold oscillation
  fun_prop

private theorem norm_oscillation (R x : ℝ) : ‖oscillation R x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem integral_oscillation_trivial (R a b : ℝ) :
    ‖∫ x in a..b, oscillation R x‖ ≤ |b - a| := by
  simpa using
    (norm_integral_le_of_norm_le_const (f := oscillation R) (C := 1) (a := a) (b := b)
      (fun x _ => (norm_oscillation R x).le))

private theorem sin_gap {d x : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) (hx' : x ≤ Real.pi-d) :
    2*d/Real.pi ≤ Real.sin x := by
  have hp := Real.pi_pos
  have hb := (div_nonneg (show 0 ≤ (2:ℝ) by norm_num) hp.le)
  by_cases hh : x ≤ Real.pi/2
  · exact ((show 2*d/Real.pi ≤ 2/Real.pi*x by
        rw [div_mul_eq_mul_div]
        gcongr)).trans (Real.mul_le_sin (hd.trans hx) hh)
  · rw [← Real.sin_pi_sub]
    exact ((show 2*d/Real.pi ≤ 2/Real.pi*(Real.pi-x) by
        rw [div_mul_eq_mul_div]
        gcongr
        linarith)).trans (Real.mul_le_sin (by linarith) (by linarith))

private theorem oscillation_derivative (R x : ℝ) :
    HasDerivAt (oscillation R)
      (oscillation R x * (I * ((-(R * Real.sin x):ℝ):ℂ))) x := by
  have hr := (Real.hasDerivAt_cos x).const_mul R
  have hc := hr.ofReal_comp.const_mul I
  unfold oscillation
  simpa only [Function.comp_def, mul_neg, Complex.ofReal_neg] using
    ((Complex.hasDerivAt_exp (I * ((R*Real.cos x:ℝ):ℂ))).comp x hc)

private def multiplier (R x : ℝ) : ℂ := (I * ((-(R * Real.sin x):ℝ):ℂ))⁻¹

private def multiplierDerivative (R x : ℝ) : ℂ :=
  -(I * ((-(R * Real.cos x):ℝ):ℂ)) / (I * ((-(R * Real.sin x):ℝ):ℂ))^2

private theorem multiplier_continuous {R a b : ℝ}
    (hn : ∀ x ∈ [[a,b]], I * ((-(R * Real.sin x):ℝ):ℂ) ≠ 0) :
    ContinuousOn (multiplier R) [[a,b]] := by
  unfold multiplier
  exact (show Continuous (fun x : ℝ => I * ((-(R * Real.sin x):ℝ):ℂ)) by fun_prop)
    |>.continuousOn.inv₀ hn

private theorem multiplierDerivative_continuous {R a b : ℝ}
    (hn : ∀ x ∈ [[a,b]], I * ((-(R * Real.sin x):ℝ):ℂ) ≠ 0) :
    ContinuousOn (multiplierDerivative R) [[a,b]] := by
  unfold multiplierDerivative
  have h1 : Continuous (fun x : ℝ => -(I * ((-(R * Real.cos x):ℝ):ℂ))) := by fun_prop
  have h2 : Continuous (fun x : ℝ => (I * ((-(R * Real.sin x):ℝ):ℂ))^2) := by fun_prop
  exact h1.continuousOn.div h2.continuousOn (fun x hx => pow_ne_zero _ (hn x hx))

private theorem multiplier_derivative (R x : ℝ) (hn : I * ((-(R * Real.sin x):ℝ):ℂ) ≠ 0) :
    HasDerivAt (multiplier R) (multiplierDerivative R x) x := by
  have hr := ((Real.hasDerivAt_sin x).const_mul R).neg
  have hc := hr.ofReal_comp.const_mul I
  exact hc.inv hn

private theorem oscillation_good {R a b m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hab : a ≤ b) (hsin : ∀ x ∈ Icc a b, m ≤ |Real.sin x|) :
    ‖∫ x in a..b, oscillation R x‖ ≤ 2/(R*m) + (b-a)/(R*m^2) := by
  have hnorm (x : ℝ) : ‖I * ((-(R * Real.sin x):ℝ):ℂ)‖ = R * |Real.sin x| := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_mul, abs_of_pos hR]
  have him (x : ℝ) (hx : x ∈ Icc a b) : I * ((-(R * Real.sin x):ℝ):ℂ) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnorm]
    exact mul_pos hR (hm.trans_le (hsin x hx))
  have him' (x : ℝ) (hx : x ∈ [[a,b]]) := him x (by simpa [uIcc_of_le hab] using hx)
  have hmul (x : ℝ) (hx : x ∈ Icc a b) : ‖multiplier R x‖ ≤ (R*m)⁻¹ := by
    rw [multiplier, norm_inv, hnorm]
    exact inv_anti₀ (mul_pos hR hm) (mul_le_mul_of_nonneg_left (hsin x hx) hR.le)
  have hmd (x : ℝ) (hx : x ∈ Icc a b) : ‖multiplierDerivative R x‖ ≤ (R*m^2)⁻¹ := by
    rw [multiplierDerivative, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hR, hnorm]
    calc
      _ ≤ (R * 1)/(R*m)^2 := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hR.le)
          (by positivity) (by gcongr; exact hsin x hx)
      _ = _ := by field_simp
  have hφ := continuous_oscillation R
  have hi := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := multiplier R) (v := oscillation R) (a := a) (b := b)
    (u' := multiplierDerivative R) (v' := fun x => oscillation R x *
      (I * ((-(R * Real.sin x):ℝ):ℂ)))
    (multiplier_continuous him') hφ.continuousOn
    (fun x hx => multiplier_derivative R x
      (him' x (Ioo_subset_Icc_self hx)))
    (fun x _ => oscillation_derivative R x)
    (multiplierDerivative_continuous him').intervalIntegrable
    ((hφ.mul (by fun_prop)).intervalIntegrable _ _)
  rw [integral_congr (g := oscillation R) (by
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
    dsimp only [multiplier]
    rw [mul_left_comm, inv_mul_cancel₀ (him x hx'), mul_one])] at hi
  rw [hi]
  have h₁ : ‖multiplier R b * oscillation R b‖ ≤ (R*m)⁻¹ := by
    simpa [norm_mul, norm_oscillation] using hmul b ⟨hab,le_rfl⟩
  have h₂ : ‖multiplier R a * oscillation R a‖ ≤ (R*m)⁻¹ := by
    simpa [norm_mul, norm_oscillation] using hmul a ⟨le_rfl,hab⟩
  have h₃ : ‖∫ x in a..b, multiplierDerivative R x * oscillation R x‖
      ≤ (R*m^2)⁻¹ * (b-a) := by
    have hh := norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun x => multiplierDerivative R x * oscillation R x)
      (C := (R*m^2)⁻¹) (fun x hx => by
        rw [norm_mul, norm_oscillation, mul_one]
        rw [uIoc_of_le hab] at hx
        exact hmd x ⟨hx.1.le,hx.2⟩)
    simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hh
  calc
    _ ≤ ‖multiplier R b * oscillation R b‖ + ‖multiplier R a * oscillation R a‖ +
            ‖∫ x in a..b, multiplierDerivative R x * oscillation R x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (R*m)⁻¹ + (R*m)⁻¹ + (R*m^2)⁻¹ * (b-a) := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

private theorem half_oscillation {R : ℝ} (hR : 1 ≤ R) :
    ‖∫ x in (0:ℝ)..Real.pi, oscillation R x‖ ≤ 30/(R ^ (1/3:ℝ)) := by
  let d := (R ^ (1/3:ℝ))⁻¹
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := by
    dsimp [d]
    exact (inv_le_one₀ (by positivity)).2 (Real.one_le_rpow hR (by norm_num))
  have hp := Real.pi_pos
  have had : d ≤ Real.pi-d := by linarith [Real.pi_gt_three]
  have hc := continuous_oscillation R
  have hsplit :
      (∫ x in (0:ℝ)..Real.pi, oscillation R x) =
      (∫ x in (0:ℝ)..d, oscillation R x) +
      (∫ x in d..Real.pi-d, oscillation R x) +
      (∫ x in Real.pi-d..Real.pi, oscillation R x) := by
    rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hg := oscillation_good (R := R) (a := d) (b := Real.pi-d)
    (m := 2*d/Real.pi) (by linarith) (by positivity) had (fun x hx => by
      have hh := sin_gap hd₀.le hx.1 hx.2
      exact hh.trans (le_abs_self _))
  have h₁ := integral_oscillation_trivial R 0 d
  have h₂ := integral_oscillation_trivial R (Real.pi-d) Real.pi
  rw [sub_zero, abs_of_pos hd₀] at h₁
  rw [show Real.pi-(Real.pi-d)=d by ring, abs_of_pos hd₀] at h₂
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add h₁ hg) h₂).trans ?_
  have hR0 : 0 < R := by linarith
  have hRd : R * d^3 = 1 := by
    dsimp [d]
    rw [inv_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ R)]
    norm_num
    exact mul_inv_cancel₀ hR0.ne'
  have ha : 2/(R*(2*d/Real.pi)) = Real.pi*d^2 := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => (2*Real.pi)*x) hRd]
  have hb : (Real.pi-d-d)/(R*(2*d/Real.pi)^2) =
      (Real.pi-d-d)*Real.pi^2*d/4 := by
    have hden : R*(2*d/Real.pi)^2 * (Real.pi^2*d/4) = 1 := by
      calc
        _ = R*d^3 := by field_simp; ring
        _ = 1 := hRd
    apply (div_eq_iff (by positivity : R*(2*d/Real.pi)^2 ≠ 0)).2
    calc
      _ = (Real.pi-d-d) * (R*(2*d/Real.pi)^2 * (Real.pi^2*d/4)) := by
        rw [hden, mul_one]
      _ = _ := by ring
  rw [ha, hb, show (30:ℝ) / R^(1/3:ℝ) = 30*d from rfl]
  have hpp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four]
  have hbb : (Real.pi-d-d)*Real.pi^2*d/4 ≤ 16*d := by
    calc
      _ ≤ (4*16)*d/4 := by gcongr; linarith [Real.pi_lt_four]
      _ = _ := by ring
  have haa : Real.pi*d^2 ≤ 4*d := by
    calc
      _ ≤ 4 * (d*1) := by rw [pow_two]; gcongr; linarith [Real.pi_lt_four]
      _ = _ := by ring
  linarith

private theorem full_oscillation {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ x in (0:ℝ)..(2*Real.pi), oscillation R x‖ ≤
      120/((1+R) ^ (1/3:ℝ)) := by
  by_cases h : 1 ≤ R
  · have hc := continuous_oscillation R
    have hi : (∫ x in Real.pi..(2*Real.pi), oscillation R x) =
        conj (∫ x in (0:ℝ)..Real.pi, oscillation R x) := by
      rw [show 2*Real.pi=Real.pi+Real.pi by ring, ← zero_add Real.pi]
      rw [show (0+Real.pi:ℝ) = Real.pi by ring]
      have he := integral_comp_add_right (f := oscillation R) (a := 0)
        (b := Real.pi) Real.pi
      rw [zero_add] at he
      rw [← he]
      rw [← intervalIntegral_conj]
      apply integral_congr
      intro x _
      change oscillation R (x+Real.pi) = star (oscillation R x)
      unfold oscillation
      change _ = conj _
      rw [Real.cos_add_pi, ← Complex.exp_conj]
      simp only [Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_neg, neg_mul]
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (0:ℝ) Real.pi)
      (hc.intervalIntegrable Real.pi _), hi]
    have hh := (norm_add_le (∫ x in (0:ℝ)..Real.pi, oscillation R x)
      (conj (∫ x in (0:ℝ)..Real.pi, oscillation R x))).trans
        (add_le_add (half_oscillation h) (show
          ‖conj (∫ x in (0:ℝ)..Real.pi, oscillation R x)‖ ≤ 30/R^(1/3:ℝ) from
            (Complex.norm_conj _).le.trans (half_oscillation h)))
    refine hh.trans ?_
    have hp : 0 < R ^ (1/3:ℝ) := by positivity
    have hcub : (1+R) ^ (1/3:ℝ) ≤ 2 * R ^ (1/3:ℝ) := calc
      _ ≤ (2*R) ^ (1/3:ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hR]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (x := 2) (y := 1/3) (by norm_num) (by norm_num)) (by positivity)
    rw [show 30/R^(1/3:ℝ)+30/R^(1/3:ℝ) = 60/R^(1/3:ℝ) by ring]
    apply (div_le_div_iff₀ hp (by positivity)).2
    linarith
  · have hcub : (1+R) ^ (1/3:ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) (show 1+R ≤ 2 by linarith) (by norm_num)).trans
        (Real.rpow_le_self_of_one_le (x := 2) (y := 1/3) (by norm_num) (by norm_num))
    refine (integral_oscillation_trivial _ _ _).trans ?_
    have hp := Real.pi_pos
    rw [sub_zero, abs_of_nonneg (by positivity)]
    apply (le_div_iff₀ (by positivity)).2
    have hprod := mul_le_mul (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) hcub
      (show 0 ≤ (1+R)^(1/3:ℝ) by positivity) (by norm_num)
    linarith


theorem phase_decay (A B φ : ℝ) :
    ‖∫ x in Set.Icc (0:ℝ) 1,
      Complex.exp (I * ((A*Real.cos (2*Real.pi*x+φ)+B*Real.sin (2*Real.pi*x+φ):ℝ):ℂ))‖
      ≤ 120 / ((1 + Real.sqrt (A^2+B^2)) ^ (1/3:ℝ)) := by
  let z : ℂ := (A:ℂ)+(B:ℂ)*I
  let R : ℝ := Real.sqrt (A^2+B^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR_eq : ‖z‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [z, Complex.mul_re, Complex.mul_im, pow_two]
  by_cases hz : z = 0
  · have ha : A = 0 := by simpa [z, Complex.mul_re] using congrArg Complex.re hz
    have hb : B = 0 := by simpa [z, Complex.mul_im] using congrArg Complex.im hz
    simp [ha,hb]
  have hRp : 0 < R := hR_eq ▸ (norm_pos_iff.mpr hz)
  have hArgC : Real.cos (Complex.arg z) = A/R := by
    rw [Complex.cos_arg hz, hR_eq]
    simp [z, Complex.mul_re]
  have hArgS : Real.sin (Complex.arg z) = B/R := by
    rw [Complex.sin_arg, hR_eq]
    simp [z, Complex.mul_im]
  have halign (x : ℝ) :
      A*Real.cos (2*Real.pi*x+φ)+B*Real.sin (2*Real.pi*x+φ)
        = R*Real.cos (2*Real.pi*x + (φ - Complex.arg z)) := by
    rw [show 2*Real.pi*x+(φ-Complex.arg z) =
      (2*Real.pi*x+φ)-Complex.arg z by ring, Real.cos_sub, hArgC, hArgS]
    field_simp
  simp_rw [halign]
  change ‖∫ x in Set.Icc (0:ℝ) 1, oscillation R (2*Real.pi*x+(φ-Complex.arg z))‖ ≤ _
  rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)), ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_mul_add
    (f := oscillation R) (c := 2*Real.pi) (by positivity) (φ-Complex.arg z)]
  have hperiod : Function.Periodic (oscillation R) (2*Real.pi) := by
    intro x
    simp [oscillation]
  have htranslate := hperiod.intervalIntegral_add_eq (φ-Complex.arg z) 0
  simp only [zero_add] at htranslate
  rw [show 2*Real.pi*0+(φ-Complex.arg z) = φ-Complex.arg z by ring,
    show 2*Real.pi*1+(φ-Complex.arg z) = φ-Complex.arg z+2*Real.pi by ring, htranslate]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < (2*Real.pi)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (full_oscillation hR) (by positivity)).trans
    (by
      have hpi : (2*Real.pi)⁻¹ ≤ 1 :=
        (inv_le_one₀ (by positivity)).2 (by linarith [Real.pi_gt_three])
      simpa using mul_le_mul_of_nonneg_right hpi
        (show 0 ≤ 120 / ((1+R)^(1/3:ℝ)) by positivity))

end Mesh12
