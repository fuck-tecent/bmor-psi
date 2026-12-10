import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.AffineEquidistA

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform Convolution


lemma aff_indicator_le_smooth {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : aff_Good T R K f) (w : ℝ) :
    ∫ u' in {u' : ℝ | |w - u'| ≤ 1 / (2 * T)}, f u' ≤
      (aff_I0 / T) * aff_smooth T f w := by
  have hint_f := aff_Good_integrable hf
  have hS : MeasurableSet {u' : ℝ | |w - u'| ≤ 1 / (2 * T)} :=
    measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      measurable_const
  have hint_k : Integrable (fun u' : ℝ => aff_kernel T (w - u') * f u') volume := by
    have hbd : ∀ x : ℝ, aff_psi0 x ≤ 1 / aff_I0 := fun x =>
      div_le_div_of_nonneg_right aff_phi0Obj.le_one aff_I0_pos.le
    refine (hint_f.const_mul (T / aff_I0)).mono' ?_ ?_
    · exact ((aff_psi0_continuous.comp (by fun_prop)).const_mul T |>.mul hf.1).aestronglyMeasurable
    · filter_upwards with u'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aff_kernel_nonneg hT _) (hf.2.1 _))]
      have hk : aff_kernel T (w - u') ≤ T / aff_I0 := by
        unfold aff_kernel
        calc T * aff_psi0 (T * (w - u'))
            ≤ T * (1 / aff_I0) := mul_le_mul_of_nonneg_left (hbd _) hT.le
          _ = T / aff_I0 := by ring
      exact mul_le_mul_of_nonneg_right hk (hf.2.1 u')
  have hle : ∀ u' ∈ {u' : ℝ | |w - u'| ≤ 1 / (2 * T)},
      f u' ≤ (aff_I0 / T) * (aff_kernel T (w - u') * f u') := by
    intro u' hu'
    have hu'' : |w - u'| ≤ 1 / (2 * T) := hu'
    have hmul : |T * (w - u')| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hT]
      have := mul_le_mul_of_nonneg_left hu'' hT.le
      have hr : T * (1 / (2 * T)) = 1 / 2 := by field_simp [hT.ne']
      linarith
    have hk : aff_kernel T (w - u') = T / aff_I0 := by
      unfold aff_kernel
      rw [aff_psi0_eq_of_abs_le hmul]
      ring
    rw [hk]
    have hcancel : aff_I0 / T * (T / aff_I0 * f u') = f u' := by
      field_simp [hT.ne', aff_I0_pos.ne']
    rw [hcancel]
  have hpos_coef : 0 ≤ aff_I0 / T := div_nonneg aff_I0_pos.le hT.le
  calc ∫ u' in {u' : ℝ | |w - u'| ≤ 1 / (2 * T)}, f u'
      ≤ ∫ u' in {u' : ℝ | |w - u'| ≤ 1 / (2 * T)},
          (aff_I0 / T) * (aff_kernel T (w - u') * f u') :=
        setIntegral_mono_on hint_f.integrableOn (hint_k.const_mul _).integrableOn hS hle
    _ ≤ ∫ u' : ℝ, (aff_I0 / T) * (aff_kernel T (w - u') * f u') :=
        setIntegral_le_integral (hint_k.const_mul _)
          (ae_of_all _ fun u' => mul_nonneg hpos_coef
            (mul_nonneg (aff_kernel_nonneg hT _) (hf.2.1 u')))
    _ = (aff_I0 / T) * aff_smooth T f w := integral_const_mul _ _

-- Layer 4: Guth-Maynard Lemma `lmm:JIteration`

def aff_psi1Obj : ContDiffBump (0 : ℝ) :=
  ⟨100, 101, by norm_num, by norm_num⟩

def aff_psi1 (x : ℝ) : ℝ := aff_psi1Obj x

def aff_I1 : ℝ := ∫ x : ℝ, aff_psi1 x

lemma aff_psi1_nonneg (x : ℝ) : 0 ≤ aff_psi1 x := aff_psi1Obj.nonneg

lemma aff_psi1_le_one (x : ℝ) : aff_psi1 x ≤ 1 := aff_psi1Obj.le_one

lemma aff_psi1_contDiff : ContDiff ℝ (⊤ : ℕ∞) aff_psi1 := aff_psi1Obj.contDiff

lemma aff_psi1_hasCompactSupport : HasCompactSupport aff_psi1 :=
  aff_psi1Obj.hasCompactSupport

lemma aff_psi1_one_of_abs_le {x : ℝ} (hx : |x| ≤ 100) : aff_psi1 x = 1 := by
  apply aff_psi1Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

lemma aff_psi1_zero_of_le_abs {x : ℝ} (hx : 101 ≤ |x|) : aff_psi1 x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (aff_psi1Obj : ℝ → ℝ) := hne
  rw [aff_psi1Obj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < 101 at hmem
  linarith

lemma aff_I1_pos : 0 < aff_I1 := by
  unfold aff_I1
  have hint : Integrable aff_psi1 volume :=
    aff_psi1_contDiff.continuous.integrable_of_hasCompactSupport aff_psi1_hasCompactSupport
  have hge : (200 : ℝ) ≤ ∫ x in Set.Icc (-100 : ℝ) 100, aff_psi1 x := by
    have hcongr : ∫ x in Set.Icc (-100 : ℝ) 100, aff_psi1 x =
        ∫ _x in Set.Icc (-100 : ℝ) 100, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      exact aff_psi1_one_of_abs_le (abs_le.mpr hx)
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hle : ∫ x in Set.Icc (-100 : ℝ) 100, aff_psi1 x ≤ ∫ x : ℝ, aff_psi1 x :=
    setIntegral_le_integral hint (ae_of_all _ aff_psi1_nonneg)
  linarith

lemma aff_norm_fourier_psi1_le (ξ : ℝ) :
    ‖gmFourier (fun y => (aff_psi1 y : ℂ)) ξ‖ ≤ aff_I1 := by
  unfold gmFourier aff_I1
  calc ‖𝓕 (fun y => (aff_psi1 y : ℂ)) ξ‖
      ≤ ∫ y : ℝ, ‖(aff_psi1 y : ℂ)‖ := Real.norm_fourier_le_integral_norm _ ξ
    _ = ∫ y : ℝ, aff_psi1 y := by
        congr 1 with y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aff_psi1_nonneg y)]

def aff_psi2Obj : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def aff_psi2 (x : ℝ) : ℝ := aff_psi2Obj x

def aff_I2 : ℝ := ∫ x : ℝ, aff_psi2 x

lemma aff_psi2_nonneg (x : ℝ) : 0 ≤ aff_psi2 x := aff_psi2Obj.nonneg

lemma aff_psi2_le_one (x : ℝ) : aff_psi2 x ≤ 1 := aff_psi2Obj.le_one

lemma aff_psi2_contDiff : ContDiff ℝ (⊤ : ℕ∞) aff_psi2 := aff_psi2Obj.contDiff

lemma aff_psi2_hasCompactSupport : HasCompactSupport aff_psi2 :=
  aff_psi2Obj.hasCompactSupport

lemma aff_psi2_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : aff_psi2 x = 1 := by
  apply aff_psi2Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

lemma aff_psi2_zero_of_le_abs {x : ℝ} (hx : 2 ≤ |x|) : aff_psi2 x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (aff_psi2Obj : ℝ → ℝ) := hne
  rw [aff_psi2Obj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < 2 at hmem
  linarith

lemma aff_I2_pos : 0 < aff_I2 := by
  unfold aff_I2
  have hint : Integrable aff_psi2 volume :=
    aff_psi2_contDiff.continuous.integrable_of_hasCompactSupport aff_psi2_hasCompactSupport
  have hge : (2 : ℝ) ≤ ∫ x in Set.Icc (-1 : ℝ) 1, aff_psi2 x := by
    have hcongr : ∫ x in Set.Icc (-1 : ℝ) 1, aff_psi2 x =
        ∫ _x in Set.Icc (-1 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      exact aff_psi2_one_of_abs_le (abs_le.mpr hx)
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hle : ∫ x in Set.Icc (-1 : ℝ) 1, aff_psi2 x ≤ ∫ x : ℝ, aff_psi2 x :=
    setIntegral_le_integral hint (ae_of_all _ aff_psi2_nonneg)
  linarith

lemma aff_norm_fourier_psi2_le (ξ : ℝ) :
    ‖gmFourier (fun y => (aff_psi2 y : ℂ)) ξ‖ ≤ aff_I2 := by
  unfold gmFourier aff_I2
  calc ‖𝓕 (fun y => (aff_psi2 y : ℂ)) ξ‖
      ≤ ∫ y : ℝ, ‖(aff_psi2 y : ℂ)‖ := Real.norm_fourier_le_integral_norm _ ξ
    _ = ∫ y : ℝ, aff_psi2 y := by
        congr 1 with y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aff_psi2_nonneg y)]

def aff_g (M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ m₁ ∈ aff_m1Set M₁,
    ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
      ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
        aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) * f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ))

def aff_S (M₂ : ℕ) (f : ℝ → ℝ) (m₁ : ℤ) (ξ : ℝ) : ℂ :=
  ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
    (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) * gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)

lemma aff_fourier_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i) volume) (ξ : ℝ) :
    gmFourier (fun u => ∑ i ∈ s, F i u) ξ = ∑ i ∈ s, gmFourier (F i) ξ := by
  unfold gmFourier
  simp only [Real.fourier_real_eq]
  have hint : ∀ i ∈ s, Integrable (fun u : ℝ => 𝐞 (-(u * ξ)) • F i u) volume := by
    intro i hi
    have h1 := (Real.fourierIntegral_convergent_iff (f := F i) ξ).2 (hF i hi)
    refine h1.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [RCLike.inner_apply', conj_trivial, mul_comm]
  have heq : (fun u : ℝ => 𝐞 (-(u * ξ)) • ∑ i ∈ s, F i u) =
      (fun u : ℝ => ∑ i ∈ s, 𝐞 (-(u * ξ)) • F i u) := by
    ext u; rw [Finset.smul_sum]
  rw [heq, aff_integral_finset_sum s _ hint]

lemma aff_g_continuous {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (M₁ M₂ M₃ : ℕ) (hf : aff_Good T R K f) : Continuous (aff_g M₁ M₂ M₃ f) := by
  unfold aff_g
  refine aff_continuous_finset_sum _ _ fun m₁ _ =>
    aff_continuous_finset_sum _ _ fun m₂ _ =>
      aff_continuous_finset_sum _ _ fun m₃ _ => ?_
  exact continuous_const.mul (hf.1.comp (by fun_prop))

lemma aff_g_integrable_complex {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (M₁ M₂ M₃ : ℕ) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hf : aff_Good T R K f) :
    Integrable (fun u : ℝ => (aff_g M₁ M₂ M₃ f u : ℂ)) volume := by
  unfold aff_g
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul]
  refine aff_integrable_finset_sum _ _ fun m₁ hm₁ =>
    aff_integrable_finset_sum _ _ fun m₂ hm₂ =>
      aff_integrable_finset_sum _ _ fun m₃ _ => ?_
  rw [aff_m1Set, Finset.mem_filter] at hm₁
  rw [Finset.mem_Icc] at hm₂
  have hm1_ne : (m₁ : ℝ) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
    have h2 : (M₁ : ℤ) ≤ |m₁| := hm₁.2.1
    have h3 : m₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at h2; linarith
    exact_mod_cast h3
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hfc := aff_Good_integrable_complex hf
  have heq : (fun u : ℝ => (f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) : ℂ)) =
      (fun u : ℝ => (fun w => (f w : ℂ))
        (((m₁ : ℝ) / (m₂ : ℝ)) * u + (m₃ : ℝ) / (m₂ : ℝ))) := by
    ext u; congr 1; congr 1; ring
  refine Integrable.const_mul ?_ _
  rw [heq]
  exact (hfc.comp_add_right _).comp_mul_left' (div_ne_zero hm1_ne hm2_pos.ne')

lemma aff_g_fourier_pre {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M₁ M₂ M₃ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hf : aff_Good T R K f) (ξ : ℝ) :
    gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ =
      ∑ m₁ ∈ aff_m1Set M₁,
        ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
          ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
            ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
              (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
              gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ) := by
  have hterm_int : ∀ m₁ ∈ aff_m1Set M₁, ∀ m₂ ∈ Finset.Icc M₂ (2 * M₂),
      ∀ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
        Integrable (fun u : ℝ =>
          ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
            (f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) : ℂ)) volume := by
    intro m₁ hm₁ m₂ hm₂ m₃ _
    rw [aff_m1Set, Finset.mem_filter] at hm₁
    rw [Finset.mem_Icc] at hm₂
    have hm1_ne : (m₁ : ℝ) ≠ 0 := by
      have h1 : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
      have h2 : (M₁ : ℤ) ≤ |m₁| := hm₁.2.1
      have h3 : m₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at h2; linarith
      exact_mod_cast h3
    have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
    have hfc := aff_Good_integrable_complex hf
    have heq : (fun u : ℝ => (f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) : ℂ)) =
        (fun u : ℝ => (fun w => (f w : ℂ))
          (((m₁ : ℝ) / (m₂ : ℝ)) * u + (m₃ : ℝ) / (m₂ : ℝ))) := by
      ext u; congr 1; congr 1; ring
    refine Integrable.const_mul ?_ _
    rw [heq]
    exact (hfc.comp_add_right _).comp_mul_left' (div_ne_zero hm1_ne hm2_pos.ne')
  have hfun : (fun u : ℝ => (aff_g M₁ M₂ M₃ f u : ℂ)) =
      (fun u : ℝ => ∑ m₁ ∈ aff_m1Set M₁, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
        ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
          ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
            (f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) : ℂ)) := by
    ext u; unfold aff_g; simp [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hfun]
  rw [aff_fourier_finset_sum _ _ (fun m₁ hm₁ =>
    aff_integrable_finset_sum _ _ fun m₂ hm₂ =>
      aff_integrable_finset_sum _ _ fun m₃ hm₃ => hterm_int m₁ hm₁ m₂ hm₂ m₃ hm₃)]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [aff_fourier_finset_sum _ _ (fun m₂ hm₂ =>
    aff_integrable_finset_sum _ _ fun m₃ hm₃ => hterm_int m₁ hm₁ m₂ hm₂ m₃ hm₃)]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [aff_fourier_finset_sum _ _ (fun m₃ hm₃ => hterm_int m₁ hm₁ m₂ hm₂ m₃ hm₃)]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  rw [aff_m1Set, Finset.mem_filter] at hm₁
  rw [Finset.mem_Icc] at hm₂
  have hm1_ne : (m₁ : ℝ) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
    have h2 : (M₁ : ℤ) ≤ |m₁| := hm₁.2.1
    have h3 : m₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at h2; linarith
    exact_mod_cast h3
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hcm : gmFourier (fun u : ℝ => ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
      (f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) : ℂ)) ξ =
      ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
        gmFourier (fun u : ℝ => (f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) : ℂ)) ξ := by
    unfold gmFourier
    simp only [Real.fourier_real_eq]
    rw [← integral_const_mul]
    congr 1 with u
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hcm, aff_fourier_affine (fun w => (f w : ℂ)) (m₃ : ℝ) hm1_ne hm2_pos ξ]
  ring

lemma aff_g_fourier_integrable {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (M₁ M₂ M₃ : ℕ) (hT : 2 ≤ T) (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hf : aff_Good T R K f) :
    Integrable (gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ))) volume := by
  have heq : gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) =
      fun ξ => ∑ m₁ ∈ aff_m1Set M₁,
        ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
          ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
            ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
              (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
              gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ) := by
    ext ξ; exact aff_g_fourier_pre hM₁ hM₂ hf ξ
  rw [heq]
  have hFf := (aff_Good_fourier_integrable hT hK hf).1
  refine aff_integrable_finset_sum _ _ fun m₁ hm₁ =>
    aff_integrable_finset_sum _ _ fun m₂ hm₂ =>
      aff_integrable_finset_sum _ _ fun m₃ _ => ?_
  rw [aff_m1Set, Finset.mem_filter] at hm₁
  rw [Finset.mem_Icc] at hm₂
  have hm1_ne : (m₁ : ℝ) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
    have h2 : (M₁ : ℤ) ≤ |m₁| := hm₁.2.1
    have h3 : m₁ ≠ 0 := by intro h0; rw [h0, abs_zero] at h2; linarith
    exact_mod_cast h3
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hcomp : Integrable (fun ξ : ℝ => gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ))
      volume :=
    hFf.comp_mul_left' (div_ne_zero hm2_pos.ne' hm1_ne)
  let c : ℂ := ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) * (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ)
  refine (hcomp.norm.const_mul ‖c‖).mono' ?_ ?_
  · have hcont_F : Continuous (gmFourier (fun u => (f u : ℂ))) := by
      unfold gmFourier
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
    have hcont_all : Continuous (fun ξ : ℝ =>
        c * Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
          gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)) :=
      (continuous_const.mul (by fun_prop)).mul (hcont_F.comp (by fun_prop))
    exact hcont_all.aestronglyMeasurable
  · filter_upwards with ξ
    change ‖c * Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
        gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma aff_g_plancherel {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M M₁ M₂ M₃ : ℕ} (hT : 2 ≤ T) (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    (hR : 0 ≤ R) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₂M : M₂ ≤ M) (hM₃ : 1 ≤ M₃) (hM₃M : M₃ ≤ M)
    (hf : aff_Good T R K f) :
    aff_energy M₁ M₂ M₃ f ≤ ∫ ξ : ℝ, ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2 := by
  have hle : ∀ u : ℝ, (aff_sum M₁ M₂ M₃ f u) ^ 2 ≤ ‖(aff_g M₁ M₂ M₃ f u : ℂ)‖ ^ 2 := by
    intro u
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 := aff_sum_nonneg M₁ M₂ M₃ hf u
    have h1 : aff_sum M₁ M₂ M₃ f u ≤ aff_g M₁ M₂ M₃ f u := by
      unfold aff_sum aff_g
      refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
      have hsub : Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ) ⊆
          Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ) := by
        intro m₃ hm₃; rw [Finset.mem_Icc] at hm₃ ⊢; omega
      refine (Finset.sum_le_sum fun m₃ hm₃ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m₃ _ _ =>
          mul_nonneg (aff_psi1_nonneg _) (hf.2.1 _))
      rw [Finset.mem_Icc] at hm₃
      have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
      have habs : |(m₃ : ℝ) / (M₃ : ℝ)| ≤ 100 := by
        rw [abs_div, abs_of_pos hM3_pos, div_le_iff₀ hM3_pos]
        have : |m₃| ≤ 100 * (M₃ : ℤ) := abs_le.mpr hm₃
        exact_mod_cast this
      rw [aff_psi1_one_of_abs_le habs, one_mul]
    nlinarith
  have hg_cont : Continuous (fun u : ℝ => (aff_g M₁ M₂ M₃ f u : ℂ)) :=
    Complex.continuous_ofReal.comp (aff_g_continuous M₁ M₂ M₃ hf)
  have hg_int := aff_g_integrable_complex M₁ M₂ M₃ hM₁ hM₂ hf
  have hFg_int := aff_g_fourier_integrable M₁ M₂ M₃ hT hK hM₁ hM₂ hf
  have hpl := aff_plancherel hg_cont hg_int hFg_int
  have hg_sq_int : Integrable (fun u : ℝ => ‖(aff_g M₁ M₂ M₃ f u : ℂ)‖ ^ 2) volume := by
    have hM_bound : ∃ Cg : ℝ, ∀ u : ℝ, ‖(aff_g M₁ M₂ M₃ f u : ℂ)‖ ≤ Cg := by
      have hsupp : HasCompactSupport (aff_g M₁ M₂ M₃ f) := by
        let B := (2 * R + 101) * (M : ℝ) / (M₁ : ℝ)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B)) ?_
        intro u hu
        by_contra hnot
        have hlt : B < |u| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          have hB0 : 0 ≤ B := by positivity
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h2
        have hzero : aff_g M₁ M₂ M₃ f u = 0 := by
          unfold aff_g
          refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ =>
            Finset.sum_eq_zero fun m₃ hm₃ => ?_
          rw [aff_m1Set, Finset.mem_filter] at hm₁
          rw [Finset.mem_Icc] at hm₂ hm₃
          have hf0 : f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)) = 0 := by
            apply hf.2.2.1
            intro hmem
            have hm1_ge : (M₁ : ℝ) ≤ |(m₁ : ℝ)| := by exact_mod_cast hm₁.2.1
            have hm2_le : (m₂ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : m₂ ≤ 2 * M)
            have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
            have hm3_abs : |(m₃ : ℝ)| ≤ 101 * (M : ℝ) := by
              have h1 : |m₃| ≤ 101 * (M₃ : ℤ) := abs_le.mpr hm₃
              have h2 : (101 * (M₃ : ℤ)) ≤ 101 * (M : ℤ) := by omega
              exact_mod_cast h1.trans h2
            have habs_div : |((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ)| ≤ R := abs_le.mpr hmem
            rw [abs_div, abs_of_pos hm2_pos, div_le_iff₀ hm2_pos] at habs_div
            have htri : |(m₁ : ℝ) * u| ≤ |(m₁ : ℝ) * u + (m₃ : ℝ)| + |(m₃ : ℝ)| := by
              simpa [abs_neg] using abs_add_le ((m₁ : ℝ) * u + (m₃ : ℝ)) (-(m₃ : ℝ))
            have hmu_le : |(m₁ : ℝ)| * |u| ≤ (2 * R + 101) * (M : ℝ) := by
              rw [← abs_mul]; nlinarith
            have hm1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
            have hmul := (div_lt_iff₀ hm1_pos).mp hlt
            have hmul2 : (M₁ : ℝ) * |u| ≤ |(m₁ : ℝ)| * |u| :=
              mul_le_mul_of_nonneg_right hm1_ge (abs_nonneg u)
            linarith
          rw [hf0, mul_zero]
        exact hu hzero
      obtain ⟨Cg, hCg⟩ := hsupp.exists_bound_of_continuous (aff_g_continuous M₁ M₂ M₃ hf)
      exact ⟨max Cg 0, fun u => by
        rw [Complex.norm_real]
        exact (hCg u).trans (le_max_left _ _)⟩
    obtain ⟨Cg, hCg⟩ := hM_bound
    refine (hg_int.norm.const_mul Cg).mono' (hg_cont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hCg u) (norm_nonneg _)
  rw [← hpl]
  unfold aff_energy
  exact integral_mono (aff_sum_integrable_sq hR hM₁ hM₂ hM₂M hM₃M hf) hg_sq_int hle

lemma aff_g_fourier_poisson {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M₁ M₂ M₃ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃)
    (hf : aff_Good T R K f) (ξ : ℝ) :
    gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ =
      ∑ m₁ ∈ aff_m1Set M₁,
        ((M₃ : ℝ) : ℂ) *
          (∑' ℓ : ℤ, gmFourier (fun y => (aff_psi1 y : ℂ))
            ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))) *
          aff_S M₂ f m₁ ξ := by
  rw [aff_g_fourier_pre hM₁ hM₂ hf ξ]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  have hfactor :
      (∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
        ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
          ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
            (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
            gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)) =
      (∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
        ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (ξ / (m₁ : ℝ)) * (m₃ : ℝ) : ℝ) : ℂ) * Complex.I)) *
        aff_S M₂ f m₁ ξ := by
    rw [Finset.sum_comm, aff_S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    have hexp : 2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ =
        2 * Real.pi * (ξ / (m₁ : ℝ)) * (m₃ : ℝ) := by ring
    rw [hexp]
    ring
  rw [hfactor]
  congr 1
  have hfin_eq_tsum :
      (∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
        ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (ξ / (m₁ : ℝ)) * (m₃ : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ∑' m₃ : ℤ,
        ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (ξ / (m₁ : ℝ)) * (m₃ : ℝ) : ℝ) : ℂ) * Complex.I) := by
    symm
    refine tsum_eq_sum fun m₃ hm₃ => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm₃
    have habs : 101 ≤ |(m₃ : ℝ) / (M₃ : ℝ)| := by
      rw [abs_div, abs_of_pos hM3_pos, le_div_iff₀ hM3_pos]
      have h1 : (101 * M₃ : ℤ) ≤ |m₃| := by
        rcases hm₃ with h | h
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      exact_mod_cast h1
    rw [aff_psi1_zero_of_le_abs habs, Complex.ofReal_zero, zero_mul]
  rw [hfin_eq_tsum, aff_poisson_bump aff_psi1 aff_psi1_contDiff aff_psi1_hasCompactSupport hM3_pos]
  rw [← tsum_mul_left]

lemma aff_g_fourier_sq_integrable {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M₁ M₂ M₃ : ℕ} (hT : 2 ≤ T) (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hf : aff_Good T R K f) :
    Integrable (fun ξ : ℝ => ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2) volume := by
  have hg_int := aff_g_integrable_complex M₁ M₂ M₃ hM₁ hM₂ hf
  have hFg_int := aff_g_fourier_integrable M₁ M₂ M₃ hT hK hM₁ hM₂ hf
  have hcont : Continuous (gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int
  let B := ∫ u : ℝ, ‖(aff_g M₁ M₂ M₃ f u : ℂ)‖
  refine (hFg_int.norm.const_mul B).mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ ξ) (norm_nonneg _)

lemma aff_region_III_bound {K : ℕ → ℝ → ℝ}
    (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε) :
    ∃ C_III : ℝ, 0 < C_III ∧
      ∀ (T R : ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
        2 ≤ T → 1 ≤ M → (M : ℝ) ≤ T ^ 5 →
        1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
        aff_Good T R K f → (∫ u : ℝ, f u) = 1 →
        ∫ ξ in {ξ : ℝ | 4 * T ^ 7 < |ξ|},
            ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2 ≤
          C_III * (M : ℝ) ^ 6 := by
  let A : ℝ := 3248 * (2 : ℝ) ^ 30 * K 30 1
  have hA_pos : 0 < A := by
    have := hK 30 1 zero_lt_one; positivity
  refine ⟨A ^ 2 + 1, by positivity, ?_⟩
  intro T R M M₁ M₂ M₃ f hT hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf hI1
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hpt : ∀ ξ : ℝ, 4 * T ^ 7 < |ξ| →
      ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2 ≤
        (A * T ^ 203) ^ 2 * |ξ| ^ (-(60 : ℤ)) := by
    intro ξ hξ
    have hξ_pos : 0 < |ξ| := by linarith [show 0 < 4 * T ^ 7 by positivity]
    have hnorm : ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ≤
        A * T ^ 203 * |ξ| ^ (-(30 : ℤ)) := by
      rw [aff_g_fourier_pre hM₁ hM₂ hf ξ]
      have hterm : ∀ m₁ ∈ aff_m1Set M₁, ∀ m₂ ∈ Finset.Icc M₂ (2 * M₂),
          ∀ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
            ‖((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
              (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
              gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖ ≤
              (2 * (M : ℝ)) * (K 30 1 * (2 : ℝ) ^ 30 * T ^ 183 * |ξ| ^ (-(30 : ℤ))) := by
        intro m₁ hm₁ m₂ hm₂ m₃ _
        rw [aff_m1Set, Finset.mem_filter] at hm₁
        rw [Finset.mem_Icc] at hm₂
        have hm1_ge : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
          have hM1_z : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
          have h1 : (1 : ℤ) ≤ |m₁| := hM1_z.trans hm₁.2.1
          exact_mod_cast h1
        have hm1_le : |(m₁ : ℝ)| ≤ 2 * (M : ℝ) := by
          have h1 : |m₁| ≤ 2 * (M₁ : ℤ) := hm₁.2.2
          have h2 : (2 * (M₁ : ℤ)) ≤ 2 * (M : ℤ) := by omega
          exact_mod_cast h1.trans h2
        have hm2_ge : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₂)
        have hm2_le : (m₂ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : m₂ ≤ 2 * M)
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have harg_ne : ((m₂ : ℝ) / (m₁ : ℝ)) * ξ ≠ 0 := by
          refine mul_ne_zero (div_ne_zero (by linarith) ?_) (abs_pos.mp hξ_pos)
          intro h0; rw [h0, abs_zero] at hm1_ge; linarith
        have harg_ge : |ξ| / (2 * T ^ 5) ≤ |((m₂ : ℝ) / (m₁ : ℝ)) * ξ| := by
          rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (m₂ : ℝ))]
          have h1 : 1 / (2 * T ^ 5) ≤ (m₂ : ℝ) / |(m₁ : ℝ)| := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]
            nlinarith
          calc |ξ| / (2 * T ^ 5)
              = (1 / (2 * T ^ 5)) * |ξ| := by ring
            _ ≤ ((m₂ : ℝ) / |(m₁ : ℝ)|) * |ξ| := mul_le_mul_of_nonneg_right h1 hξ_pos.le
        have hratio : T / |((m₂ : ℝ) / (m₁ : ℝ)) * ξ| ≤ 2 * T ^ 6 / |ξ| := by
          have h1 : T / |((m₂ : ℝ) / (m₁ : ℝ)) * ξ| ≤ T / (|ξ| / (2 * T ^ 5)) :=
            div_le_div_of_nonneg_left hTpos.le (by positivity) harg_ge
          refine h1.trans_eq ?_
          field_simp [hξ_pos.ne']
        have hF_bd : ‖gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖ ≤
            K 30 1 * (2 : ℝ) ^ 30 * T ^ 183 * |ξ| ^ (-(30 : ℤ)) := by
          have h1 := hf.2.2.2 30 1 zero_lt_one (((m₂ : ℝ) / (m₁ : ℝ)) * ξ) harg_ne
          rw [Real.rpow_one, hI1, mul_one] at h1
          have hpow : (T / |((m₂ : ℝ) / (m₁ : ℝ)) * ξ|) ^ 30 ≤ (2 * T ^ 6 / |ξ|) ^ 30 :=
            pow_le_pow_left₀ (by positivity) hratio 30
          calc ‖gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖
              ≤ K 30 1 * T * (2 * T ^ 6 / |ξ|) ^ 30 * T ^ 2 := by
                have hKpos := hK 30 1 zero_lt_one
                exact h1.trans (by gcongr)
            _ = K 30 1 * (2 : ℝ) ^ 30 * T ^ 183 * |ξ| ^ (-(30 : ℤ)) := by
                rw [div_pow, mul_pow, zpow_neg, show (30 : ℤ) = ((30 : ℕ) : ℤ) by rfl, zpow_natCast]
                field_simp [hξ_pos.ne']
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (aff_psi1_nonneg _),
          abs_of_nonneg (div_nonneg (by linarith) (abs_nonneg _))]
        have hpsi : aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) ≤ 1 := aff_psi1_le_one _
        have hcoef : (m₂ : ℝ) / |(m₁ : ℝ)| ≤ 2 * (M : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          exact hm2_le.trans (le_mul_of_one_le_right (by positivity) hm1_ge)
        have hprod1 : aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) * ((m₂ : ℝ) / |(m₁ : ℝ)|) ≤ 2 * (M : ℝ) := by
          calc aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) * ((m₂ : ℝ) / |(m₁ : ℝ)|)
              ≤ 1 * (2 * (M : ℝ)) :=
                mul_le_mul hpsi hcoef (div_nonneg (by linarith) (abs_nonneg _)) zero_le_one
            _ = 2 * (M : ℝ) := one_mul _
        exact mul_le_mul hprod1 hF_bd (norm_nonneg _) (by positivity)
      let Bterm : ℝ := (2 * (M : ℝ)) * (K 30 1 * (2 : ℝ) ^ 30 * T ^ 183 * |ξ| ^ (-(30 : ℤ)))
      have hBterm_nonneg : 0 ≤ Bterm := by
        have := hK 30 1 zero_lt_one; positivity
      have hsum_bd : ‖∑ m₁ ∈ aff_m1Set M₁, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
          ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ),
            ((aff_psi1 ((m₃ : ℝ) / (M₃ : ℝ)) : ℝ) : ℂ) *
              (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((m₃ : ℝ) / (m₁ : ℝ)) * ξ : ℝ) : ℂ) * Complex.I) *
              gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖ ≤
          ((aff_m1Set M₁).card : ℝ) * ((Finset.Icc M₂ (2 * M₂)).card : ℝ) *
            ((Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ)).card : ℝ) * Bterm := by
        calc _ ≤ ∑ m₁ ∈ aff_m1Set M₁, ‖∑ m₂ ∈ Finset.Icc M₂ (2 * M₂), _‖ := norm_sum_le _ _
          _ ≤ ∑ m₁ ∈ aff_m1Set M₁, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
                ‖∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ), _‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ ≤ ∑ m₁ ∈ aff_m1Set M₁, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
                ∑ m₃ ∈ Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ), Bterm :=
              Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₃ hm₃ => hterm m₁ hm₁ m₂ hm₂ m₃ hm₃)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hc3 : ((Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ)).card : ℝ) ≤ 203 * (M₃ : ℝ) := by
        have hc : (Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ)).card = 202 * M₃ + 1 := by
          rw [Int.card_Icc]; omega
        have : (Finset.Icc (-(101 * M₃ : ℤ)) (101 * M₃ : ℤ)).card ≤ 203 * M₃ := by omega
        exact_mod_cast this
      have hM1_le : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁M
      have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂M
      have hM3_le : (M₃ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₃M
      have hM4 : (M : ℝ) ^ 4 ≤ T ^ 20 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg M) hMT5 4
        linarith [show (T ^ 5) ^ 4 = T ^ 20 by ring]
      calc _ ≤ (4 * (M₁ : ℝ)) * (2 * (M₂ : ℝ)) * (203 * (M₃ : ℝ)) * Bterm := by
            refine hsum_bd.trans ?_
            have h1 := aff_m1Set_card_le M₁ hM₁
            have h2 := aff_Icc_M2_card_le M₂ hM₂
            gcongr
        _ ≤ (4 * (M : ℝ)) * (2 * (M : ℝ)) * (203 * (M : ℝ)) * Bterm := by gcongr
        _ = (M : ℝ) ^ 4 * (3248 * (2 : ℝ) ^ 30 * K 30 1 * T ^ 183 * |ξ| ^ (-(30 : ℤ))) := by
            dsimp only [Bterm]; ring
        _ ≤ T ^ 20 * (3248 * (2 : ℝ) ^ 30 * K 30 1 * T ^ 183 * |ξ| ^ (-(30 : ℤ))) := by
            have := hK 30 1 zero_lt_one
            gcongr
        _ = A * T ^ 203 * |ξ| ^ (-(30 : ℤ)) := by dsimp only [A]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← zpow_natCast (|ξ| ^ (-(30 : ℤ))) 2, ← zpow_mul]
    norm_num
  have hS : MeasurableSet {ξ : ℝ | 4 * T ^ 7 < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail60 : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(60 : ℤ))) {ξ : ℝ | 4 * T ^ 7 < |ξ|} volume := by
    rw [aff_set_abs_gt_eq (4 * T ^ 7)]
    exact IntegrableOn.union (aff_integrable_inv_pow_Ioi (by positivity) (by norm_num))
      (aff_integrable_inv_pow_Iio (by positivity) (by norm_num))
  have hint_g2 := aff_g_fourier_sq_integrable (M₃ := M₃) hT hK hM₁ hM₂ hf
  have hval := aff_integral_inv_pow_abs_gt (a := 4 * T ^ 7) (k := 60) (by positivity) (by norm_num)
  have hM6 : (1 : ℝ) ≤ (M : ℝ) ^ 6 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact one_le_pow₀ this
  calc ∫ ξ in {ξ : ℝ | 4 * T ^ 7 < |ξ|}, ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2
      ≤ ∫ ξ in {ξ : ℝ | 4 * T ^ 7 < |ξ|}, (A * T ^ 203) ^ 2 * |ξ| ^ (-(60 : ℤ)) :=
        setIntegral_mono_on hint_g2.integrableOn (htail60.const_mul _) hS fun ξ hξ => hpt ξ hξ
    _ = (A * T ^ 203) ^ 2 * ∫ ξ in {ξ : ℝ | 4 * T ^ 7 < |ξ|}, |ξ| ^ (-(60 : ℤ)) :=
        integral_const_mul _ _
    _ = (A * T ^ 203) ^ 2 * (2 * (4 * T ^ 7) ^ (1 - (60 : ℝ)) / ((60 : ℝ) - 1)) := by
        rw [show (-(60 : ℤ)) = -((60 : ℕ) : ℤ) by rfl, hval]
        simp only [Nat.cast_ofNat]
    _ ≤ A ^ 2 * 1 := by
        have hpow : (4 * T ^ 7) ^ (1 - (60 : ℝ)) ≤ (T ^ 7) ^ (1 - (60 : ℝ)) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [show 0 < T ^ 7 by positivity])
            (by norm_num)
        have hrp : (T ^ 7) ^ (1 - (60 : ℝ)) = (T ^ 413)⁻¹ := by
          rw [show (1 - (60 : ℝ)) = (-59 : ℝ) by norm_num, Real.rpow_neg (by positivity),
            show (59 : ℝ) = ((59 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
        have hfrac : 2 * (4 * T ^ 7) ^ (1 - (60 : ℝ)) / ((60 : ℝ) - 1) ≤ (T ^ 413)⁻¹ := by
          have h1 : 2 * (4 * T ^ 7) ^ (1 - (60 : ℝ)) / ((60 : ℝ) - 1) ≤
              2 * (T ^ 413)⁻¹ / 59 := by
            rw [← hrp]
            have : (60 : ℝ) - 1 = 59 := by norm_num
            rw [this]
            gcongr
          have h2 : 2 * (T ^ 413)⁻¹ / 59 ≤ (T ^ 413)⁻¹ := by
            have : 0 ≤ (T ^ 413)⁻¹ := by positivity
            linarith
          exact h1.trans h2
        have hT406 : (T ^ 203) ^ 2 * (T ^ 413)⁻¹ ≤ 1 := by
          rw [← pow_mul, mul_inv_le_iff₀ (by positivity), one_mul]
          exact pow_le_pow_right₀ hT1 (by norm_num)
        calc (A * T ^ 203) ^ 2 * (2 * (4 * T ^ 7) ^ (1 - (60 : ℝ)) / ((60 : ℝ) - 1))
            ≤ (A * T ^ 203) ^ 2 * (T ^ 413)⁻¹ :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = A ^ 2 * ((T ^ 203) ^ 2 * (T ^ 413)⁻¹) := by ring
          _ ≤ A ^ 2 * 1 := mul_le_mul_of_nonneg_left hT406 (by positivity)
    _ ≤ (A ^ 2 + 1) * (M : ℝ) ^ 6 := by nlinarith

def aff_Near (M₁ M₂ M₃ : ℕ) (T η : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ m₁ ∈ aff_m1Set M₁,
    ∑ ℓ ∈ Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ),
      if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
        ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
          ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ
      else 0

lemma aff_S_norm_le {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hf : aff_Good T R K f) (hI1 : ∫ u : ℝ, f u = 1)
    {m₁ : ℤ} (hm₁ : m₁ ∈ aff_m1Set M₁) (ξ : ℝ) :
    ‖aff_S M₂ f m₁ ξ‖ ≤ 4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ) := by
  unfold aff_S
  rw [aff_m1Set, Finset.mem_filter] at hm₁
  have hm1_ge : (M₁ : ℝ) ≤ |(m₁ : ℝ)| := by exact_mod_cast hm₁.2.1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  calc ‖∑ m₂ ∈ Finset.Icc M₂ (2 * M₂), _‖
      ≤ ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
          ‖(((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
            gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖ := norm_sum_le _ _
    _ ≤ ∑ _m₂ ∈ Finset.Icc M₂ (2 * M₂), (2 * (M₂ : ℝ) / (M₁ : ℝ)) := by
        refine Finset.sum_le_sum fun m₂ hm₂ => ?_
        rw [Finset.mem_Icc] at hm₂
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))]
        have hF := aff_Good_norm_fourier_le hf (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)
        rw [hI1] at hF
        have hdiv : (m₂ : ℝ) / |(m₁ : ℝ)| ≤ 2 * (M₂ : ℝ) / (M₁ : ℝ) := by
          have hm2_le : (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂.2
          exact div_le_div₀ (by positivity) hm2_le hM1_pos hm1_ge
        calc (m₂ : ℝ) / |(m₁ : ℝ)| * ‖gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ)‖
            ≤ (2 * (M₂ : ℝ) / (M₁ : ℝ)) * 1 := mul_le_mul hdiv hF (norm_nonneg _) (by positivity)
          _ = 2 * (M₂ : ℝ) / (M₁ : ℝ) := mul_one _
    _ = ((Finset.Icc M₂ (2 * M₂)).card : ℝ) * (2 * (M₂ : ℝ) / (M₁ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (M₂ : ℝ)) * (2 * (M₂ : ℝ) / (M₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right (aff_Icc_M2_card_le M₂ hM₂) (by positivity)
    _ = 4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ) := by ring

lemma aff_continuous_finset_sum_complex {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous (fun u => ∑ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa := hF a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun u => ∑ i ∈ insert a s, F i u) = fun u => F a u + ∑ i ∈ s, F i u := by
      ext u; exact Finset.sum_insert ha
    rw [heq]; exact hfa.add hfs

lemma aff_Near_integrableOn {T R η : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {M₁ M₂ M₃ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hf : aff_Good T R K f) (hI1 : ∫ u : ℝ, f u = 1) (A : ℝ) :
    IntegrableOn (fun ξ : ℝ => ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2) (Set.Icc (-A) A) volume := by
  have hcont_F : Continuous (gmFourier (fun u => (f u : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
  have hcont_psi1 : Continuous (gmFourier (fun y => (aff_psi1 y : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂
      (aff_psi1_contDiff.continuous.integrable_of_hasCompactSupport aff_psi1_hasCompactSupport).ofReal
  let Lset := Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ)
  let term : ℤ → ℤ → ℝ → ℂ := fun m₁ ℓ ξ =>
    if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
      ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
        ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ
    else 0
  have hNear_eq : aff_Near M₁ M₂ M₃ T η f = fun ξ => ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset, term m₁ ℓ ξ := rfl
  have hmeas_Near : Measurable (aff_Near M₁ M₂ M₃ T η f) := by
    rw [hNear_eq]
    refine Finset.measurable_sum _ fun m₁ _ => Finset.measurable_sum _ fun ℓ _ => ?_
    have hcont_lin : Continuous (fun ξ : ℝ => (ℓ : ℝ) - ξ / (m₁ : ℝ)) :=
      continuous_const.sub (continuous_id.div_const _)
    have hset : MeasurableSet {ξ : ℝ | (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η} :=
      measurableSet_le (measurable_const.mul (continuous_abs.comp hcont_lin).measurable)
        measurable_const
    have hcont_S : Continuous (aff_S M₂ f m₁) := by
      unfold aff_S
      exact aff_continuous_finset_sum_complex (Finset.Icc M₂ (2 * M₂))
        (fun m₂ ξ => (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
          gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ))
        (fun m₂ _ => continuous_const.mul (hcont_F.comp (continuous_const.mul continuous_id)))
    have hval : Measurable (fun ξ : ℝ =>
        ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
          ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ) :=
      ((continuous_const.mul (hcont_psi1.comp (continuous_const.mul hcont_lin))).mul hcont_S).measurable
    exact hval.ite hset measurable_const
  let B0 : ℝ := (M₃ : ℝ) * aff_I1 * (4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ))
  let B : ℝ := ((aff_m1Set M₁).card : ℝ) * (Lset.card : ℝ) * B0
  have hB0_nonneg : 0 ≤ B0 := by have := aff_I1_pos; positivity
  have hbd : ∀ ξ : ℝ, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤ B ^ 2 := by
    intro ξ
    have h1 : ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ≤ B := by
      rw [hNear_eq]
      have hterm_le : ∀ m₁ ∈ aff_m1Set M₁, ∀ ℓ ∈ Lset, ‖term m₁ ℓ ξ‖ ≤ B0 := by
        intro m₁ hm₁ ℓ _
        dsimp only [term, B0]
        split_ifs
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg M₃)]
          have h1 := aff_norm_fourier_psi1_le ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))
          have h2 := aff_S_norm_le hM₁ hM₂ hf hI1 hm₁ ξ
          have h12 : (M₃ : ℝ) * ‖gmFourier (fun y => (aff_psi1 y : ℂ))
              ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))‖ ≤ (M₃ : ℝ) * aff_I1 :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M₃)
          exact mul_le_mul h12 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg M₃) aff_I1_pos.le)
        · rw [norm_zero]; exact hB0_nonneg
      calc ‖∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset, term m₁ ℓ ξ‖
          ≤ ∑ m₁ ∈ aff_m1Set M₁, ‖∑ ℓ ∈ Lset, term m₁ ℓ ξ‖ := norm_sum_le _ _
        _ ≤ ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset, ‖term m₁ ℓ ξ‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ _m₁ ∈ aff_m1Set M₁, ∑ _ℓ ∈ Lset, B0 :=
            Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun ℓ hℓ => hterm_le m₁ hm₁ ℓ hℓ
        _ = B := by simp [B, Finset.sum_const, nsmul_eq_mul]; ring
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B ^ 2)).mono'
    (hmeas_Near.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hbd ξ

lemma aff_near_far_split {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ (T R : ℝ) (K : ℕ → ℝ → ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
        (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε) →
        2 ≤ T → 1 ≤ M → 1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
        aff_Good T R K f → (∫ u : ℝ, f u) = 1 →
        ∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7),
            ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2 ≤
          2 * (∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7), ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2) +
            C_far * (M : ℝ) ^ 6 := by
  let N₁ : ℕ := Nat.ceil (4 / η) + 2
  have hN1_ge2 : 2 ≤ N₁ := by omega
  obtain ⟨CN, hCN_pos, hCN⟩ := aff_bump_fourier_decay aff_psi1 aff_psi1_contDiff
    aff_psi1_hasCompactSupport N₁
  let C_far : ℝ := 16 * (64 * CN) ^ 2 + 1
  refine ⟨C_far, by positivity, ?_⟩
  intro T R K M M₁ M₂ M₃ f hK hT hM hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf hI1
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTη_ge1 : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  have hM3_ge1 : (1 : ℝ) ≤ (M₃ : ℝ) := by exact_mod_cast hM₃
  have hdiff_bd : ∀ ξ ∈ Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7),
      ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ‖ ≤
        64 * CN * (M₃ : ℝ) * (M₂ : ℝ) ^ 2 * T ^ (-4 : ℝ) := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ 4 * T ^ 7 := abs_le.mpr hξ
    rw [aff_g_fourier_poisson hM₁ hM₂ hM₃ hf ξ, aff_Near, ← Finset.sum_sub_distrib]
    have hterm : ∀ m₁ ∈ aff_m1Set M₁,
        ‖((M₃ : ℝ) : ℂ) *
            (∑' ℓ : ℤ, gmFourier (fun y => (aff_psi1 y : ℂ))
              ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))) * aff_S M₂ f m₁ ξ -
          ∑ ℓ ∈ Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ),
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
              ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
                ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ
            else 0‖ ≤
          16 * CN * (M₃ : ℝ) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) * T ^ (-4 : ℝ) := by
      intro m₁ hm₁
      let F : ℤ → ℂ := fun ℓ =>
        gmFourier (fun y => (aff_psi1 y : ℂ)) ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))
      let Lmax : ℤ := Nat.ceil (5 * T ^ 7)
      have hhm1 := hm₁
      rw [aff_m1Set, Finset.mem_filter] at hhm1
      have hm1_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m₁| := by
          have : (1 : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₁
          linarith [hhm1.2.1]
        exact_mod_cast h1
      have hnear_eq :
          (∑ ℓ ∈ Finset.Icc (-Lmax) Lmax,
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
              ((M₃ : ℝ) : ℂ) * F ℓ * aff_S M₂ f m₁ ξ
            else 0) =
          ((M₃ : ℝ) : ℂ) *
            (∑' ℓ : ℤ, if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then F ℓ else 0) *
            aff_S M₂ f m₁ ξ := by
        have h1 : (∑ ℓ ∈ Finset.Icc (-Lmax) Lmax,
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
              ((M₃ : ℝ) : ℂ) * F ℓ * aff_S M₂ f m₁ ξ
            else 0) =
            ((M₃ : ℝ) : ℂ) *
              (∑ ℓ ∈ Finset.Icc (-Lmax) Lmax,
                if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then F ℓ else 0) *
              aff_S M₂ f m₁ ξ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          split_ifs <;> ring
        rw [h1]
        congr 2
        symm
        refine tsum_eq_sum fun ℓ hℓ => ?_
        refine ite_eq_right_iff.mpr fun hle => ?_
        exfalso
        have hℓ_abs : |(ℓ : ℝ)| ≤ 5 * T ^ 7 := by
          have hsub : |(ℓ : ℝ)| - |ξ / (m₁ : ℝ)| ≤ |(ℓ : ℝ) - ξ / (m₁ : ℝ)| :=
            abs_sub_abs_le_abs_sub _ _
          have hdiv1 : |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η := by
            have : |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| := by
              nlinarith [abs_nonneg ((ℓ : ℝ) - ξ / (m₁ : ℝ))]
            linarith
          have hdiv2 : |ξ / (m₁ : ℝ)| ≤ 4 * T ^ 7 := by
            rw [abs_div]
            exact (div_le_self (abs_nonneg ξ) hm1_ge1).trans hξ_abs
          have hTη7 : T ^ η ≤ T ^ 7 := by
            rw [← Real.rpow_natCast T 7]
            exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num; linarith)
          linarith
        have hmem : ℓ ∈ Finset.Icc (-Lmax) Lmax := by
          rw [Finset.mem_Icc]
          have hceil : (5 * T ^ 7 : ℝ) ≤ (Lmax : ℝ) := by
            dsimp only [Lmax]
            rw [Int.cast_natCast]
            exact Nat.le_ceil (5 * T ^ 7)
          have h1 : ((-Lmax : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
            push_cast; linarith [(abs_le.mp hℓ_abs).1]
          have h2 : (ℓ : ℝ) ≤ (Lmax : ℝ) := by linarith [(abs_le.mp hℓ_abs).2]
          exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩
        exact hℓ hmem
      have htail := aff_tsum_tail_bound (L := (M₃ : ℝ)) (B := T ^ η) (C := CN) (N := N₁)
        hM3_pos hTη_ge1 hCN_pos.le hN1_ge2 (fun ℓ => ‖F ℓ‖) (ξ / (m₁ : ℝ))
        (fun _ => norm_nonneg _) (fun ℓ hℓ => by
          have hbd := hCN ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))
          have habs : |(M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))| = (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| := by
            rw [abs_mul, abs_of_pos hM3_pos]
          rw [habs] at hbd
          have hpos : 0 < ((M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)|) ^ N₁ := by
            have : 0 < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| := by linarith
            positivity
          rw [le_div_iff₀' hpos]
          have h1 : ((M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)|) ^ N₁ * ‖F ℓ‖ ≤
              (1 + ((M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)|) ^ N₁) * ‖F ℓ‖ := by
            nlinarith [norm_nonneg (F ℓ)]
          exact h1.trans hbd)
      have hnear_summ : Summable (fun ℓ : ℤ =>
          if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then F ℓ else 0) := by
        refine summable_of_ne_finset_zero (s := Finset.Icc (-Lmax) Lmax) fun ℓ hℓ => ?_
        refine ite_eq_right_iff.mpr fun hle => ?_
        exfalso
        have hℓ_abs : |(ℓ : ℝ)| ≤ 5 * T ^ 7 := by
          have hsub : |(ℓ : ℝ)| - |ξ / (m₁ : ℝ)| ≤ |(ℓ : ℝ) - ξ / (m₁ : ℝ)| :=
            abs_sub_abs_le_abs_sub _ _
          have hdiv1 : |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η := by
            have : |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| := by
              nlinarith [abs_nonneg ((ℓ : ℝ) - ξ / (m₁ : ℝ))]
            linarith
          have hdiv2 : |ξ / (m₁ : ℝ)| ≤ 4 * T ^ 7 := by
            rw [abs_div]
            exact (div_le_self (abs_nonneg ξ) hm1_ge1).trans hξ_abs
          have hTη7 : T ^ η ≤ T ^ 7 := by
            rw [← Real.rpow_natCast T 7]
            exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num; linarith)
          linarith
        have hmem : ℓ ∈ Finset.Icc (-Lmax) Lmax := by
          rw [Finset.mem_Icc]
          have hceil : (5 * T ^ 7 : ℝ) ≤ (Lmax : ℝ) := by
            dsimp only [Lmax]
            rw [Int.cast_natCast]
            exact Nat.le_ceil (5 * T ^ 7)
          have h1 : ((-Lmax : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
            push_cast; linarith [(abs_le.mp hℓ_abs).1]
          have h2 : (ℓ : ℝ) ≤ (Lmax : ℝ) := by linarith [(abs_le.mp hℓ_abs).2]
          exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩
        exact hℓ hmem
      have hfar_summ_norm : Summable (fun ℓ : ℤ =>
          ‖if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0‖) := by
        refine htail.1.congr fun ℓ => ?_
        split_ifs <;> simp
      have hfar_summ : Summable (fun ℓ : ℤ =>
          if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0) :=
        hfar_summ_norm.of_norm
      have hF_split : (∑' ℓ : ℤ, F ℓ) -
          (∑' ℓ : ℤ, if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then F ℓ else 0) =
          ∑' ℓ : ℤ, if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0 := by
        have hadd : (fun ℓ : ℤ => F ℓ) = fun ℓ : ℤ =>
            (if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then F ℓ else 0) +
            (if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0) := by
          ext ℓ
          rcases le_or_gt ((M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)|) (T ^ η) with h | h
          · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
              ite_eq_right_iff.mpr (fun hgt => (not_lt.mpr h hgt).elim), add_zero]
          · rw [ite_eq_right_iff.mpr (fun hle => (not_le.mpr h hle).elim),
              ite_eq_left_iff.mpr (fun hn => (hn h).elim), zero_add]
        rw [hadd, hnear_summ.tsum_add hfar_summ]
        ring
      rw [hnear_eq]
      have hfac_sub : ((M₃ : ℝ) : ℂ) * (∑' ℓ : ℤ, F ℓ) * aff_S M₂ f m₁ ξ -
          ((M₃ : ℝ) : ℂ) *
            (∑' ℓ : ℤ, if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then F ℓ else 0) *
            aff_S M₂ f m₁ ξ =
          ((M₃ : ℝ) : ℂ) *
            (∑' ℓ : ℤ, if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0) *
            aff_S M₂ f m₁ ξ := by
        rw [← hF_split]; ring
      rw [hfac_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM3_pos]
      have htsum_norm : ‖∑' ℓ : ℤ, if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0‖ ≤
          4 * CN * T ^ (-4 : ℝ) := by
        calc ‖∑' ℓ : ℤ, if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0‖
            ≤ ∑' ℓ : ℤ, ‖if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0‖ :=
              norm_tsum_le_tsum_norm hfar_summ_norm
          _ = ∑' ℓ : ℤ, if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then ‖F ℓ‖ else 0 := by
              refine tsum_congr fun ℓ => ?_; split_ifs <;> simp
          _ ≤ 2 * CN * ((T ^ η) ^ (-(N₁ : ℤ)) +
                (T ^ η) ^ (1 - (N₁ : ℤ)) / ((M₃ : ℝ) * ((N₁ : ℝ) - 1))) := htail.2
          _ ≤ 4 * CN * T ^ (-4 : ℝ) := by
              have hN1_real : 4 / η + 1 ≤ (N₁ : ℝ) - 1 := by
                have hceil : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
                have hN1_eq : (N₁ : ℝ) = (Nat.ceil (4 / η) : ℝ) + 2 := by dsimp only [N₁]; push_cast; ring
                linarith
              have hexp1 : η * (1 - (N₁ : ℝ)) ≤ -4 := by
                have : 4 / η ≤ (N₁ : ℝ) - 1 := by linarith
                have hmul := mul_le_mul_of_nonneg_left this hη.le
                rw [mul_div_cancel₀ 4 hη.ne'] at hmul
                linarith
              have hpow1 : (T ^ η) ^ (1 - (N₁ : ℤ)) ≤ T ^ (-4 : ℝ) := by
                rw [← Real.rpow_intCast, ← Real.rpow_mul hTpos.le]
                refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
                push_cast; exact hexp1
              have hpow0 : (T ^ η) ^ (-(N₁ : ℤ)) ≤ (T ^ η) ^ (1 - (N₁ : ℤ)) := by
                rw [← Real.rpow_intCast, ← Real.rpow_intCast]
                exact Real.rpow_le_rpow_of_exponent_le hTη_ge1 (by push_cast; linarith)
              have hden_ge1 : 1 ≤ (M₃ : ℝ) * ((N₁ : ℝ) - 1) := by
                have h1 : (1 : ℝ) ≤ (N₁ : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_ge2
                  linarith
                nlinarith
              have hdiv_le : (T ^ η) ^ (1 - (N₁ : ℤ)) / ((M₃ : ℝ) * ((N₁ : ℝ) - 1)) ≤
                  (T ^ η) ^ (1 - (N₁ : ℤ)) :=
                div_le_self (zpow_nonneg (by positivity) _) hden_ge1
              nlinarith
      have hS_bd := aff_S_norm_le hM₁ hM₂ hf hI1 hm₁ ξ
      calc (M₃ : ℝ) * ‖∑' ℓ : ℤ, if T ^ η < (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| then F ℓ else 0‖ *
            ‖aff_S M₂ f m₁ ξ‖
          ≤ (M₃ : ℝ) * (4 * CN * T ^ (-4 : ℝ)) * (4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ)) := by
            gcongr
        _ = 16 * CN * (M₃ : ℝ) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) * T ^ (-4 : ℝ) := by ring
    have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
    calc ‖∑ m₁ ∈ aff_m1Set M₁, _‖
        ≤ ∑ m₁ ∈ aff_m1Set M₁, _ := norm_sum_le _ _
      _ ≤ ∑ _m₁ ∈ aff_m1Set M₁, (16 * CN * (M₃ : ℝ) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) * T ^ (-4 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((aff_m1Set M₁).card : ℝ) *
            (16 * CN * (M₃ : ℝ) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) * T ^ (-4 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (M₁ : ℝ)) * (16 * CN * (M₃ : ℝ) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) * T ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (aff_m1Set_card_le M₁ hM₁) (by positivity)
      _ = 64 * CN * (M₃ : ℝ) * (M₂ : ℝ) ^ 2 * T ^ (-4 : ℝ) := by
          field_simp [hM1_pos.ne']; ring
  -- Combine `‖g‖^2 ≤ 2 ‖Near‖^2 + 2 ‖g - Near‖^2` and integrate over `[-4 T^7, 4 T^7]`
  have hint_g := (aff_g_fourier_sq_integrable (M₃ := M₃) hT hK hM₁ hM₂ hf).integrableOn
    (s := Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7))
  have hint_N := aff_Near_integrableOn (T := T) (η := η) (M₃ := M₃) hM₁ hM₂ hf hI1 (4 * T ^ 7)
  let D : ℝ := 2 * (64 * CN * (M₃ : ℝ) * (M₂ : ℝ) ^ 2 * T ^ (-4 : ℝ)) ^ 2
  have hpt_sq : ∀ ξ ∈ Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7),
      ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2 ≤
        2 * ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 + D := by
    intro ξ hξ
    have htri : ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ≤
        ‖aff_Near M₁ M₂ M₃ T η f ξ‖ +
        ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ‖ := by
      simpa using norm_add_le (aff_Near M₁ M₂ M₃ T η f ξ)
        (gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ)
    have h1 := hdiff_bd ξ hξ
    have h2 : ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2 ≤
        2 * ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 +
        2 * ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 := by
      nlinarith [norm_nonneg (aff_Near M₁ M₂ M₃ T η f ξ),
        norm_nonneg (gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ),
        norm_nonneg (gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ),
        sq_nonneg (‖aff_Near M₁ M₂ M₃ T η f ξ‖ -
          ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ‖)]
    have h3 : ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ - aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤
        (64 * CN * (M₃ : ℝ) * (M₂ : ℝ) ^ 2 * T ^ (-4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    dsimp only [D]
    linarith
  have hvol : volume.real (Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7)) = 8 * T ^ 7 := by
    rw [Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [show 0 < 4 * T ^ 7 by positivity])]
    ring
  have hD_vol : (8 * T ^ 7) * D ≤ C_far * (M : ℝ) ^ 6 := by
    have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂M
    have hM3_le : (M₃ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₃M
    have hT_pow : T ^ 7 * (T ^ (-4 : ℝ)) ^ 2 ≤ 1 := by
      rw [← Real.rpow_natCast (T ^ (-4 : ℝ)) 2, ← Real.rpow_mul hTpos.le,
        ← Real.rpow_natCast T 7, ← Real.rpow_add hTpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
    have hM6 : (M₃ : ℝ) ^ 2 * (M₂ : ℝ) ^ 4 ≤ (M : ℝ) ^ 6 := by
      calc (M₃ : ℝ) ^ 2 * (M₂ : ℝ) ^ 4
          ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 4 := by gcongr
        _ = (M : ℝ) ^ 6 := by ring
    dsimp only [D, C_far]
    calc (8 * T ^ 7) * (2 * (64 * CN * (M₃ : ℝ) * (M₂ : ℝ) ^ 2 * T ^ (-4 : ℝ)) ^ 2)
        = (16 * (64 * CN) ^ 2) * ((M₃ : ℝ) ^ 2 * (M₂ : ℝ) ^ 4) * (T ^ 7 * (T ^ (-4 : ℝ)) ^ 2) := by
          ring
      _ ≤ (16 * (64 * CN) ^ 2) * ((M : ℝ) ^ 6) * 1 := by gcongr
      _ ≤ (16 * (64 * CN) ^ 2 + 1) * (M : ℝ) ^ 6 := by
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) M) 6]
  have hD_int : IntegrableOn (fun _ : ℝ => D) (Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7)) volume :=
    integrableOn_const (by simp)
  have hND_int : IntegrableOn (fun ξ : ℝ => 2 * ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 + D)
      (Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7)) volume :=
    (hint_N.const_mul 2).add hD_int
  calc ∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7),
          ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f u : ℂ)) ξ‖ ^ 2
      ≤ ∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7),
          (2 * ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 + D) :=
        setIntegral_mono_on hint_g hND_int measurableSet_Icc hpt_sq
    _ = (∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7), 2 * ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2) +
        (∫ _ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7), D) :=
        integral_add (hint_N.const_mul 2) hD_int
    _ = 2 * (∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7), ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2) +
        (8 * T ^ 7) * D := by
        rw [integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
    _ ≤ 2 * (∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7), ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2) +
        C_far * (M : ℝ) ^ 6 := by linarith

lemma aff_card_int_in_interval (a b : ℝ) (hab : a ≤ b) :
    ∀ s : Finset ℤ, (∀ n ∈ s, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) →
      (s.card : ℝ) ≤ (b - a) + 1 := by
  intro s hs
  let lo : ℤ := Int.ceil a
  let hi : ℤ := Int.floor b
  have hsub : s ⊆ Finset.Icc lo hi := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (hs n hn).1, Int.le_floor.mpr (hs n hn).2⟩
  have hc1 : (s.card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rcases le_or_gt lo hi with h | h
  · have hc2 : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      rw [Int.card_Icc]
      have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
      have hreal : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by rw [this]
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one] at hreal
      linarith
    have hlo : a ≤ (lo : ℝ) := Int.le_ceil a
    have hhi : (hi : ℝ) ≤ b := Int.floor_le b
    linarith
  · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (not_le.mpr h)
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hc1
    linarith

lemma aff_region_I_bound {T R η : ℝ} {K : ℕ → ℝ → ℝ} {M M₁ M₂ M₃ : ℕ} {f : ℝ → ℝ}
    (hT : 2 ≤ T) (hη : 0 < η) (hM₁ : 1 ≤ M₁) (hM₁M : M₁ ≤ M)
    (hM₂ : 1 ≤ M₂) (hM₂M : M₂ ≤ M) (hM₃ : 1 ≤ M₃) (hM₃M : M₃ ≤ M)
    (hf : aff_Good T R K f) (hI1 : ∫ u : ℝ, f u = 1) :
    let Ξ₀ : ℝ := 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
    ∫ ξ in Set.Icc (-Ξ₀) Ξ₀, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤
      400000 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 := by
  intro Ξ₀
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  have hM3_ge1 : (1 : ℝ) ≤ (M₃ : ℝ) := by exact_mod_cast hM₃
  have hpt : ∀ ξ ∈ Set.Icc (-Ξ₀) Ξ₀,
      ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ≤
        16 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * (M₂ : ℝ) ^ 2 := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ Ξ₀ := abs_le.mpr hξ
    unfold aff_Near
    have hinner : ∀ m₁ ∈ aff_m1Set M₁,
        ‖∑ ℓ ∈ Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ),
          if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
            ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
              ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ
          else 0‖ ≤
          4 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) := by
      intro m₁ hm₁
      let Aℓ := (Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ)).filter
        (fun ℓ : ℤ => (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η)
      have hhm1 := hm₁
      rw [aff_m1Set, Finset.mem_filter] at hhm1
      have hm1_ge : (M₁ : ℝ) ≤ |(m₁ : ℝ)| := by exact_mod_cast hhm1.2.1
      have hA_card : (Aℓ.card : ℝ) ≤ 8 * T ^ η / (M₃ : ℝ) + 1 := by
        have hpos_r : 0 ≤ 4 * T ^ η / (M₃ : ℝ) := by positivity
        refine (aff_card_int_in_interval (-(4 * T ^ η / (M₃ : ℝ))) (4 * T ^ η / (M₃ : ℝ))
          (by linarith) Aℓ ?_).trans_eq (by ring)
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        have h1 : |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η / (M₃ : ℝ) :=
          (le_div_iff₀' hM3_pos).mpr hℓ.2
        have h2 : |ξ / (m₁ : ℝ)| ≤ 3 * T ^ η / (M₃ : ℝ) := by
          rw [abs_div]
          calc |ξ| / |(m₁ : ℝ)|
              ≤ Ξ₀ / (M₁ : ℝ) := div_le_div₀ (by positivity) hξ_abs hM1_pos hm1_ge
            _ = 3 * T ^ η / (M₃ : ℝ) := by
                dsimp only [Ξ₀]; field_simp [hM1_pos.ne', hM3_pos.ne']
        have h3 : |(ℓ : ℝ)| ≤ 4 * T ^ η / (M₃ : ℝ) := by
          have htri := abs_add_le ((ℓ : ℝ) - ξ / (m₁ : ℝ)) (ξ / (m₁ : ℝ))
          have heq : (ℓ : ℝ) - ξ / (m₁ : ℝ) + ξ / (m₁ : ℝ) = (ℓ : ℝ) := by ring
          rw [heq] at htri
          have hsum4 : T ^ η / (M₃ : ℝ) + 3 * T ^ η / (M₃ : ℝ) = 4 * T ^ η / (M₃ : ℝ) := by ring
          linarith
        exact abs_le.mp h3
      have hsum_eq :
          (∑ ℓ ∈ Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ),
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then
              ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
                ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ
            else 0) =
          ∑ ℓ ∈ Aℓ,
            ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
              ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ := by
        rw [Finset.sum_filter]
      rw [hsum_eq]
      calc ‖∑ ℓ ∈ Aℓ, _‖
          ≤ ∑ ℓ ∈ Aℓ, ‖((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
              ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ))) * aff_S M₂ f m₁ ξ‖ := norm_sum_le _ _
        _ ≤ ∑ _ℓ ∈ Aℓ, ((M₃ : ℝ) * aff_I1 * (4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ))) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM3_pos]
            have h1 := aff_norm_fourier_psi1_le ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))
            have h2 := aff_S_norm_le hM₁ hM₂ hf hI1 hm₁ ξ
            have h12 : (M₃ : ℝ) * ‖gmFourier (fun y => (aff_psi1 y : ℂ))
                ((M₃ : ℝ) * ((ℓ : ℝ) - ξ / (m₁ : ℝ)))‖ ≤ (M₃ : ℝ) * aff_I1 :=
              mul_le_mul_of_nonneg_left h1 hM3_pos.le
            exact mul_le_mul h12 h2 (norm_nonneg _) (mul_nonneg hM3_pos.le aff_I1_pos.le)
        _ = (Aℓ.card : ℝ) * ((M₃ : ℝ) * aff_I1 * (4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * T ^ η / (M₃ : ℝ) + 1) * ((M₃ : ℝ) * aff_I1 * (4 * (M₂ : ℝ) ^ 2 / (M₁ : ℝ))) := by
            have := aff_I1_pos
            exact mul_le_mul_of_nonneg_right hA_card (by positivity)
        _ = 4 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ)) := by
            field_simp [hM3_pos.ne', hM1_pos.ne']
    calc ‖∑ m₁ ∈ aff_m1Set M₁, _‖
        ≤ ∑ m₁ ∈ aff_m1Set M₁, _ := norm_sum_le _ _
      _ ≤ ∑ _m₁ ∈ aff_m1Set M₁, (4 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = ((aff_m1Set M₁).card : ℝ) *
            (4 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (M₁ : ℝ)) * (4 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * ((M₂ : ℝ) ^ 2 / (M₁ : ℝ))) := by
          have := aff_I1_pos
          exact mul_le_mul_of_nonneg_right (aff_m1Set_card_le M₁ hM₁) (by positivity)
      _ = 16 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * (M₂ : ℝ) ^ 2 := by
          field_simp [hM1_pos.ne']; ring
  have hint_N := aff_Near_integrableOn (T := T) (η := η) (M₃ := M₃) hM₁ hM₂ hf hI1 Ξ₀
  let P : ℝ := 16 * aff_I1 * (8 * T ^ η + (M₃ : ℝ)) * (M₂ : ℝ) ^ 2
  have hvol : volume.real (Set.Icc (-Ξ₀) Ξ₀) = 2 * Ξ₀ := by
    rw [Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [show 0 ≤ Ξ₀ by positivity])]
    ring
  have hM1_le : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁M
  have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂M
  have hM3_le : (M₃ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₃M
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by linarith [show (1 : ℝ) ≤ (M₁ : ℝ) by exact_mod_cast hM₁]
  calc ∫ ξ in Set.Icc (-Ξ₀) Ξ₀, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2
      ≤ ∫ _ξ in Set.Icc (-Ξ₀) Ξ₀, P ^ 2 := by
        refine setIntegral_mono_on hint_N (integrableOn_const (by simp)) measurableSet_Icc
          fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hpt ξ hξ) 2
    _ = (2 * Ξ₀) * P ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, hvol]
    _ = (6 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)) *
          (256 * aff_I1 ^ 2 * (8 * T ^ η + (M₃ : ℝ)) ^ 2 * (M₂ : ℝ) ^ 4) := by
        dsimp only [Ξ₀, P]; ring
    _ ≤ (6 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)) *
          (256 * aff_I1 ^ 2 * (128 * (T ^ η) ^ 2 + 2 * (M₃ : ℝ) ^ 2) * (M₂ : ℝ) ^ 4) := by
        have hsq : (8 * T ^ η + (M₃ : ℝ)) ^ 2 ≤ 128 * (T ^ η) ^ 2 + 2 * (M₃ : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (8 * T ^ η - (M₃ : ℝ))]
        gcongr
    _ = 196608 * aff_I1 ^ 2 * (T ^ η) ^ 3 * ((M₁ : ℝ) * (M₂ : ℝ) ^ 4 / (M₃ : ℝ)) +
        3072 * aff_I1 ^ 2 * T ^ η * ((M₁ : ℝ) * (M₂ : ℝ) ^ 4 * (M₃ : ℝ)) := by
        field_simp [hM3_pos.ne']; ring
    _ ≤ 196608 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 +
        3072 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 := by
        have hT3 : (T ^ η) ^ 3 = T ^ (3 * η) := by
          rw [← Real.rpow_natCast (T ^ η) 3, ← Real.rpow_mul hTpos.le]
          ring_nf
        have hT13 : T ^ η ≤ T ^ (3 * η) :=
          Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        have hm1 : (M₁ : ℝ) * (M₂ : ℝ) ^ 4 / (M₃ : ℝ) ≤ (M : ℝ) ^ 6 := by
          calc (M₁ : ℝ) * (M₂ : ℝ) ^ 4 / (M₃ : ℝ)
              ≤ (M₁ : ℝ) * (M₂ : ℝ) ^ 4 := div_le_self (by positivity) hM3_ge1
            _ ≤ (M : ℝ) * (M : ℝ) ^ 4 := by gcongr
            _ = (M : ℝ) ^ 5 := by ring
            _ ≤ (M : ℝ) ^ 6 := pow_le_pow_right₀ hM_ge1 (by norm_num)
        have hm2 : (M₁ : ℝ) * (M₂ : ℝ) ^ 4 * (M₃ : ℝ) ≤ (M : ℝ) ^ 6 := by
          calc (M₁ : ℝ) * (M₂ : ℝ) ^ 4 * (M₃ : ℝ)
              ≤ (M : ℝ) * (M : ℝ) ^ 4 * (M : ℝ) := by gcongr
            _ = (M : ℝ) ^ 6 := by ring
        rw [hT3]
        gcongr
    _ ≤ 400000 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 := by
        have hpos : 0 ≤ aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 := by positivity
        linarith

def aff_Tsum (M₂ M₃ : ℕ) (f : ℝ → ℝ) (ℓ : ℤ) (τ : ℝ) : ℂ :=
  ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
    ((m₂ : ℝ) : ℂ) *
      gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ)

lemma aff_Tsum_continuous {T R : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (M₂ M₃ : ℕ) (ℓ : ℤ) (hf : aff_Good T R K f) :
    Continuous (aff_Tsum M₂ M₃ f ℓ) := by
  have hcont_F : Continuous (gmFourier (fun u => (f u : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
  unfold aff_Tsum
  exact aff_continuous_finset_sum_complex (Finset.Icc M₂ (2 * M₂))
    (fun m₂ τ => ((m₂ : ℝ) : ℂ) *
      gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ))
    (fun m₂ _ => continuous_const.mul
      (hcont_F.comp (continuous_const.add (continuous_const.mul continuous_id))))

lemma aff_S_comp_affine {M₂ M₃ : ℕ} {f : ℝ → ℝ} {m₁ : ℤ} (ℓ : ℤ) (τ : ℝ)
    (hm₁ : (m₁ : ℝ) ≠ 0) :
    aff_S M₂ f m₁ ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ) =
      ((|(m₁ : ℝ)|⁻¹ : ℝ) : ℂ) * aff_Tsum M₂ M₃ f ℓ τ := by
  unfold aff_S aff_Tsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  have harg : ((m₂ : ℝ) / (m₁ : ℝ)) * ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ) =
      (ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ := by
    field_simp [hm₁]
  rw [harg, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  ring

lemma aff_continuous_finset_sum_complex_prod {ι : Type*} (s : Finset ι)
    (F : ι → ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa := hF a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun p => ∑ i ∈ insert a s, F i p) = fun p => F a p + ∑ i ∈ s, F i p := by
      ext p; exact Finset.sum_insert ha
    rw [heq]; exact hfa.add hfs

def aff_Z1 (M₃ : ℕ) (T η : ℝ) (m₂ m₂' : ℕ) (u u' : ℝ) : ℂ :=
  ∫ τ in Set.Icc (-(T ^ η)) (T ^ η), Complex.exp
    (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
      Complex.I)

def aff_Z2 (L₂ : ℝ) (m₂ m₂' : ℕ) (u u' : ℝ) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (-(Nat.ceil (2 * L₂) : ℤ)) (Nat.ceil (2 * L₂) : ℤ),
    ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) * Complex.I)

lemma aff_Z1_norm_le (M₃ : ℕ) {T η : ℝ} (hT : 2 ≤ T) (m₂ m₂' : ℕ) (u u' : ℝ) :
    ‖aff_Z1 M₃ T η m₂ m₂' u u'‖ ≤ 2 * T ^ η := by
  have hTpos : 0 < T := by linarith
  dsimp only [aff_Z1]
  have hvol : volume.real (Set.Icc (-(T ^ η)) (T ^ η)) = 2 * T ^ η := by
    rw [Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [show 0 < T ^ η by positivity])]
    ring
  calc ‖∫ τ in Set.Icc (-(T ^ η)) (T ^ η), _‖
      ≤ ∫ τ in Set.Icc (-(T ^ η)) (T ^ η), ‖Complex.exp
          (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
            Complex.I)‖ := norm_integral_le_integral_norm _
    _ = ∫ _τ in Set.Icc (-(T ^ η)) (T ^ η), (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Icc fun τ _ => ?_
        exact Complex.norm_exp_ofReal_mul_I _
    _ = 2 * T ^ η := by rw [setIntegral_const, smul_eq_mul, hvol, mul_one]

lemma aff_Sigma_II_prod_eq {f : ℝ → ℝ} {M₃ : ℕ}
    (ℓ : ℤ) (m₂ m₂' : ℕ) (τ : ℝ) :
    gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ) *
    starRingEnd ℂ
      (gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ)) =
    ∫ u : ℝ, ∫ u' : ℝ,
      ((f u * f u' : ℝ) : ℂ) *
        Complex.exp
          (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
            Complex.I) *
        Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
          Complex.I) := by
  set y₁ : ℝ := (ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ
  set y₂ : ℝ := (ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ
  have hF1 : gmFourier (fun u => (f u : ℂ)) y₁ =
      ∫ u : ℝ, Complex.exp (((-2 * Real.pi * u * y₁ : ℝ) : ℂ) * Complex.I) * (f u : ℂ) := by
    unfold gmFourier
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [smul_eq_mul]
  have hF2 : starRingEnd ℂ (gmFourier (fun u => (f u : ℂ)) y₂) =
      ∫ u' : ℝ, Complex.exp (((2 * Real.pi * u' * y₂ : ℝ) : ℂ) * Complex.I) * (f u' : ℂ) := by
    unfold gmFourier
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun u' => ?_)
    dsimp only
    rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofReal]
    congr 2
    push_cast
    ring
  rw [hF1, hF2, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u' => ?_)
  dsimp only
  have hexp :
      Complex.exp (((-2 * Real.pi * u * y₁ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * u' * y₂ : ℝ) : ℂ) * Complex.I) =
      Complex.exp
        (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
          Complex.I) *
      Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
        Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 2
    dsimp only [y₁, y₂]
    ring
  have hmul_comm : ∀ a b c d : ℂ, a * b * (c * d) = b * d * (a * c) := fun _ _ _ _ => by ring
  rw [hmul_comm, hexp, ← Complex.ofReal_mul, ← mul_assoc]

lemma aff_Sigma_II_fubini_term {T R η : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M₃ : ℕ}
    (hf : aff_Good T R K f) (ℓ : ℤ) (m₂ m₂' : ℕ) :
    ∫ τ in Set.Icc (-(T ^ η)) (T ^ η),
      gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ) *
      starRingEnd ℂ
        (gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ)) =
    ∫ u : ℝ, ∫ u' : ℝ,
      ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
        Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
          Complex.I) := by
  let Iτ := Set.Icc (-(T ^ η)) (T ^ η)
  have hcongr_τ : (∫ τ in Iτ,
      gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ) *
      starRingEnd ℂ
        (gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ))) =
      ∫ τ in Iτ, ∫ u : ℝ, ∫ u' : ℝ,
        ((f u * f u' : ℝ) : ℂ) *
          Complex.exp
            (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
              Complex.I) *
          Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
            Complex.I) :=
    integral_congr_ae (ae_of_all _ fun τ => aff_Sigma_II_prod_eq (f := f) (M₃ := M₃) ℓ m₂ m₂' τ)
  change (∫ τ in Iτ, _) = _
  rw [hcongr_τ]
  -- First swap `∫ τ in Iτ` with `∫ u`
  let Φ : ℝ → ℝ → ℝ → ℂ := fun τ u u' =>
    ((f u * f u' : ℝ) : ℂ) *
      Complex.exp
        (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
          Complex.I) *
      Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
        Complex.I)
  have hΦ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => Φ p.1.1 p.1.2 p.2) := by
    dsimp only [Φ]
    have hf1 : Continuous (fun p : (ℝ × ℝ) × ℝ => ((f p.1.2 * f p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hf.1.comp (continuous_snd.comp continuous_fst)).mul
        (hf.1.comp continuous_snd))
    have he1 : Continuous (fun p : (ℝ × ℝ) × ℝ => Complex.exp
        (((2 * Real.pi * p.1.1 * (((m₂' : ℝ) / (M₃ : ℝ)) * p.2 -
          ((m₂ : ℝ) / (M₃ : ℝ)) * p.1.2) : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
          ((continuous_const.mul continuous_snd).sub
            (continuous_const.mul (continuous_snd.comp continuous_fst))))).mul continuous_const)
    have he2 : Continuous (fun p : (ℝ × ℝ) × ℝ => Complex.exp
        (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * p.2 - (m₂ : ℝ) * p.1.2) : ℝ) : ℂ) *
          Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.mul continuous_snd).sub
          (continuous_const.mul (continuous_snd.comp continuous_fst))))).mul continuous_const)
    exact (hf1.mul he1).mul he2
  have hΦ_norm : ∀ τ u u', ‖Φ τ u u'‖ = f u * f u' := by
    intro τ u u'
    dsimp only [Φ]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hf.2.1 u) (hf.2.1 u'))]
  let μτ := volume.restrict Iτ
  have hμτ_fin : IsFiniteMeasure μτ :=
    ⟨by dsimp only [μτ, Iτ]; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hswap1 : Integrable (fun p : ℝ × ℝ => ∫ u' : ℝ, Φ p.1 p.2 u') (μτ.prod volume) := by
    have hint3 : Integrable (fun p : (ℝ × ℝ) × ℝ => Φ p.1.1 p.1.2 p.2)
        ((μτ.prod volume).prod volume) := by
      have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ => (1 : ℝ) * f p.1.2 * f p.2)
          ((μτ.prod volume).prod volume) := by
        have h12 : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * f q.2) (μτ.prod volume) :=
          (integrable_const (1 : ℝ)).mul_prod (aff_Good_integrable hf)
        exact h12.mul_prod (aff_Good_integrable hf)
      refine hdom.mono' hΦ_cont.aestronglyMeasurable ?_
      filter_upwards with p
      rw [hΦ_norm, one_mul]
    exact hint3.integral_prod_left
  change (∫ τ, (∫ u : ℝ, ∫ u' : ℝ, Φ τ u u') ∂μτ) = _
  rw [integral_integral_swap hswap1]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  have hswap2 : Integrable (fun p : ℝ × ℝ => Φ p.1 u p.2) (μτ.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => f u * f p.2) (μτ.prod volume) :=
      (integrable_const (f u)).mul_prod (aff_Good_integrable hf)
    have hc2 : Continuous (fun p : ℝ × ℝ => Φ p.1 u p.2) := by
      dsimp only [Φ]
      refine ((Complex.continuous_ofReal.comp (continuous_const.mul (hf.1.comp continuous_snd))).mul ?_).mul ?_
      · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul
            ((continuous_const.mul continuous_snd).sub continuous_const))).mul continuous_const)
      · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_const.mul continuous_snd).sub continuous_const))).mul
            continuous_const)
    refine hdom.mono' hc2.aestronglyMeasurable ?_
    filter_upwards with p
    rw [hΦ_norm]
  rw [integral_integral_swap hswap2]
  refine integral_congr_ae (ae_of_all _ fun u' => ?_)
  dsimp only [Φ, aff_Z1, μτ, Iτ]
  have hrew : (fun τ : ℝ => ((f u * f u' : ℝ) : ℂ) *
      Complex.exp
        (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
          Complex.I) *
      Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
        Complex.I)) =
      (fun τ : ℝ => ((f u * f u' : ℝ) : ℂ) *
        (Complex.exp
          (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * u' - ((m₂ : ℝ) / (M₃ : ℝ)) * u) : ℝ) : ℂ) *
            Complex.I) *
        Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
          Complex.I))) := by ext τ; rw [mul_assoc]
  rw [hrew, integral_const_mul, integral_mul_const, ← mul_assoc]

lemma aff_Sigma_II_Z2_bound {T R η CN2 : ℝ} {N₂ M₂ : ℕ}
    (hT : 2 ≤ T) (hR21 : R ≤ 21) (hη : 0 < η) (hη_le : η ≤ 1 / 100) (hM₂ : 1 ≤ M₂)
    (hN2_ge2 : 2 ≤ N₂) (hN2_ge : 4 / η + 1 ≤ (N₂ : ℝ) - 1)
    (hCN2_pos : 0 < CN2)
    (hCN2 : ∀ ξ : ℝ, (1 + |ξ| ^ N₂) * ‖gmFourier (fun y => (aff_psi2 y : ℂ)) ξ‖ ≤ CN2)
    (hL2_ge1 : 1 ≤ 2 * T ^ (1 + η) / (M₂ : ℝ))
    {m₂ m₂' : ℕ} (hm₂ : m₂ ∈ Finset.Icc M₂ (2 * M₂)) (hm₂' : m₂' ∈ Finset.Icc M₂ (2 * M₂))
    {u u' : ℝ} (hu : u ∈ Set.Icc (-R) R) (hu' : u' ∈ Set.Icc (-R) R) :
    let L₂ : ℝ := 2 * T ^ (1 + η) / (M₂ : ℝ)
    ‖aff_Z2 L₂ m₂ m₂' u u'‖ ≤
      6 * CN2 * T ^ (-2 : ℝ) +
      L₂ * aff_I2 * ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
        if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (1 : ℝ) else 0 := by
  intro L₂
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTη_ge1 : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  have hL2_pos : 0 < L₂ := by linarith
  let Lset := Finset.Icc (-(Nat.ceil (2 * L₂) : ℤ)) (Nat.ceil (2 * L₂) : ℤ)
  rw [Finset.mem_Icc] at hm₂ hm₂'
  set α : ℝ := (m₂' : ℝ) * u' - (m₂ : ℝ) * u
  have hZ2_pois : aff_Z2 L₂ m₂ m₂' u u' =
      ∑' j : ℤ, (L₂ : ℂ) * gmFourier (fun y => (aff_psi2 y : ℂ)) (L₂ * ((j : ℝ) - α)) := by
    dsimp only [aff_Z2]
    have hfin : (∑ ℓ ∈ Lset, ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (ℓ : ℝ) * α : ℝ) : ℂ) * Complex.I)) =
        ∑' ℓ : ℤ, ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * α * (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hcomm : ∀ ℓ : ℤ,
          Complex.exp (((2 * Real.pi * (ℓ : ℝ) * α : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * α * (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) := fun ℓ => by
        congr 2; exact_mod_cast (by ring : 2 * Real.pi * (ℓ : ℝ) * α = 2 * Real.pi * α * (ℓ : ℝ))
      simp_rw [hcomm]
      symm
      refine tsum_eq_sum fun ℓ hℓ => ?_
      dsimp only [Lset] at hℓ
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hℓ
      have hceil : 2 * L₂ ≤ (Nat.ceil (2 * L₂) : ℝ) := Nat.le_ceil _
      have habs : 2 ≤ |(ℓ : ℝ) / L₂| := by
        rw [abs_div, abs_of_pos hL2_pos, le_div_iff₀ hL2_pos]
        rcases hℓ with h | h
        · have h1 : (ℓ : ℝ) < -(Nat.ceil (2 * L₂) : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (Nat.ceil (2 * L₂) : ℝ) < (ℓ : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      rw [aff_psi2_zero_of_le_abs habs, Complex.ofReal_zero, zero_mul]
    rw [hfin]
    exact aff_poisson_bump aff_psi2 aff_psi2_contDiff aff_psi2_hasCompactSupport hL2_pos α
  rw [hZ2_pois]
  let F : ℤ → ℂ := fun j =>
    (L₂ : ℂ) * gmFourier (fun y => (aff_psi2 y : ℂ)) (L₂ * ((j : ℝ) - α))
  let Jset := Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ)
  have hnear_mem : ∀ j : ℤ, L₂ * |(j : ℝ) - α| ≤ T ^ η →
      j ∈ Jset ∧ |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) := by
    intro j hj
    have hdiv : |(j : ℝ) - α| ≤ (M₂ : ℝ) / (2 * T) := by
      have h1 : |(j : ℝ) - α| ≤ T ^ η / L₂ := (le_div_iff₀' hL2_pos).mpr hj
      refine h1.trans_eq ?_
      dsimp only [L₂]
      have hTpow : T ^ (1 + η) = T * T ^ η := by
        rw [Real.rpow_add hTpos, Real.rpow_one]
      rw [hTpow]
      have hTη_ne : T ^ η ≠ 0 := (by positivity : 0 < T ^ η).ne'
      field_simp [hTpos.ne', hM2_pos.ne', hTη_ne]
    have hm2'_ge : (M₂ : ℝ) ≤ (m₂' : ℝ) := by exact_mod_cast hm₂'.1
    have hm2'_pos : (0 : ℝ) < (m₂' : ℝ) := by linarith
    have hm2'_le : (m₂' : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂'.2
    have hm2_le : (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂.2
    have hu_abs : |u| ≤ 21 := (abs_le.mpr hu).trans hR21
    have hu'_abs : |u'| ≤ 21 := (abs_le.mpr hu').trans hR21
    constructor
    · dsimp only [Jset]
      rw [Finset.mem_Icc]
      have hα_abs : |α| ≤ 84 * (M₂ : ℝ) := by
        dsimp only [α]
        calc |(m₂' : ℝ) * u' - (m₂ : ℝ) * u|
            ≤ |(m₂' : ℝ) * u'| + |(m₂ : ℝ) * u| := abs_sub _ _
          _ = (m₂' : ℝ) * |u'| + (m₂ : ℝ) * |u| := by
              have h1 : |(m₂' : ℝ)| = (m₂' : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
              have h2 : |(m₂ : ℝ)| = (m₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
              rw [abs_mul, abs_mul, h1, h2]
          _ ≤ (2 * (M₂ : ℝ)) * 21 + (2 * (M₂ : ℝ)) * 21 := by nlinarith [abs_nonneg u, abs_nonneg u']
          _ = 84 * (M₂ : ℝ) := by ring
      have hMT : (M₂ : ℝ) / (2 * T) ≤ (M₂ : ℝ) := div_le_self hM2_pos.le (by linarith)
      have hj_abs : |(j : ℝ)| ≤ 100 * (M₂ : ℝ) := by
        have htri := abs_add_le ((j : ℝ) - α) α
        have heq : (j : ℝ) - α + α = (j : ℝ) := by ring
        rw [heq] at htri
        linarith
      have h1 : ((-(100 * M₂ : ℤ) : ℤ) : ℝ) ≤ (j : ℝ) := by
        push_cast; linarith [(abs_le.mp hj_abs).1]
      have h2 : (j : ℝ) ≤ ((100 * M₂ : ℤ) : ℝ) := by
        push_cast; linarith [(abs_le.mp hj_abs).2]
      exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩
    · have heq : ((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u' = ((j : ℝ) - α) / (m₂' : ℝ) := by
        dsimp only [α]; field_simp [hm2'_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos hm2'_pos]
      calc |(j : ℝ) - α| / (m₂' : ℝ)
          ≤ ((M₂ : ℝ) / (2 * T)) / (M₂ : ℝ) := div_le_div₀ (by positivity) hdiv hM2_pos hm2'_ge
        _ = 1 / (2 * T) := by field_simp [hM2_pos.ne', hTpos.ne']
  have htail := aff_tsum_tail_bound (L := L₂) (B := T ^ η) (C := L₂ * CN2) (N := N₂)
    hL2_pos hTη_ge1 (by positivity) hN2_ge2 (fun j => ‖F j‖) α
    (fun _ => norm_nonneg _) (fun j hj => by
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL2_pos]
      have hbd := hCN2 (L₂ * ((j : ℝ) - α))
      have habs : |L₂ * ((j : ℝ) - α)| = L₂ * |(j : ℝ) - α| := by rw [abs_mul, abs_of_pos hL2_pos]
      rw [habs] at hbd
      have hpos : 0 < (L₂ * |(j : ℝ) - α|) ^ N₂ := by
        have : 0 < L₂ * |(j : ℝ) - α| := by linarith
        positivity
      rw [le_div_iff₀' hpos]
      calc (L₂ * |(j : ℝ) - α|) ^ N₂ *
            (L₂ * ‖gmFourier (fun y => (aff_psi2 y : ℂ)) (L₂ * ((j : ℝ) - α))‖)
          = L₂ * ((L₂ * |(j : ℝ) - α|) ^ N₂ *
              ‖gmFourier (fun y => (aff_psi2 y : ℂ)) (L₂ * ((j : ℝ) - α))‖) := by ring
        _ ≤ L₂ * ((1 + (L₂ * |(j : ℝ) - α|) ^ N₂) *
              ‖gmFourier (fun y => (aff_psi2 y : ℂ)) (L₂ * ((j : ℝ) - α))‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hL2_pos.le
            nlinarith [norm_nonneg (gmFourier (fun y => (aff_psi2 y : ℂ)) (L₂ * ((j : ℝ) - α)))]
        _ ≤ L₂ * CN2 := mul_le_mul_of_nonneg_left hbd hL2_pos.le)
  have hnear_summ : Summable (fun j : ℤ => if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0) := by
    refine summable_of_ne_finset_zero (s := Jset) fun j hj => ?_
    refine ite_eq_right_iff.mpr fun hle => ?_
    exact (hj (hnear_mem j hle).1).elim
  have hfar_summ_norm : Summable (fun j : ℤ =>
      ‖if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0‖) :=
    htail.1.congr fun j => by split_ifs <;> simp
  have hfar_summ : Summable (fun j : ℤ => if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0) :=
    hfar_summ_norm.of_norm
  have hsplit_F : (∑' j : ℤ, F j) =
      (∑' j : ℤ, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0) +
      (∑' j : ℤ, if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0) := by
    have hadd : (fun j : ℤ => F j) = fun j : ℤ =>
        (if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0) +
        (if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0) := by
      ext j
      rcases le_or_gt (L₂ * |(j : ℝ) - α|) (T ^ η) with h | h
      · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          ite_eq_right_iff.mpr (fun hgt => (not_lt.mpr h hgt).elim), add_zero]
      · rw [ite_eq_right_iff.mpr (fun hle => (not_le.mpr h hle).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim), zero_add]
    rw [hadd, hnear_summ.tsum_add hfar_summ]
  have hfar_bd : ‖∑' j : ℤ, if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0‖ ≤
      6 * CN2 * T ^ (-2 : ℝ) := by
    calc ‖∑' j : ℤ, if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0‖
        ≤ ∑' j : ℤ, ‖if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0‖ :=
          norm_tsum_le_tsum_norm hfar_summ_norm
      _ = ∑' j : ℤ, if T ^ η < L₂ * |(j : ℝ) - α| then ‖F j‖ else 0 :=
          tsum_congr fun j => by split_ifs <;> simp
      _ ≤ 2 * (L₂ * CN2) * ((T ^ η) ^ (-(N₂ : ℤ)) +
            (T ^ η) ^ (1 - (N₂ : ℤ)) / (L₂ * ((N₂ : ℝ) - 1))) := htail.2
      _ = 2 * CN2 * (L₂ * (T ^ η) ^ (-(N₂ : ℤ)) +
            (T ^ η) ^ (1 - (N₂ : ℤ)) / ((N₂ : ℝ) - 1)) := by
          field_simp [hL2_pos.ne']
      _ ≤ 6 * CN2 * T ^ (-2 : ℝ) := by
          have hexp1 : η * (1 - (N₂ : ℝ)) ≤ -4 := by
            have : 4 / η ≤ (N₂ : ℝ) - 1 := by linarith
            have hmul := mul_le_mul_of_nonneg_left this hη.le
            rw [mul_div_cancel₀ 4 hη.ne'] at hmul
            linarith
          have hL2_le : L₂ ≤ 2 * T ^ (1 + η) := by
            dsimp only [L₂]
            exact div_le_self (by positivity) (by exact_mod_cast hM₂)
          have hterm1 : L₂ * (T ^ η) ^ (-(N₂ : ℤ)) ≤ 2 * T ^ (-2 : ℝ) := by
            calc L₂ * (T ^ η) ^ (-(N₂ : ℤ))
                ≤ (2 * T ^ (1 + η)) * (T ^ η) ^ (-(N₂ : ℤ)) :=
                  mul_le_mul_of_nonneg_right hL2_le (zpow_nonneg (by positivity) _)
              _ = 2 * T ^ (1 + η + η * (-(N₂ : ℝ))) := by
                  rw [← Real.rpow_intCast, ← Real.rpow_mul hTpos.le, mul_assoc,
                    ← Real.rpow_add hTpos]
                  push_cast; rfl
              _ ≤ 2 * T ^ (-2 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
                  exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
          have hterm2 : (T ^ η) ^ (1 - (N₂ : ℤ)) / ((N₂ : ℝ) - 1) ≤ T ^ (-2 : ℝ) := by
            have hden : (1 : ℝ) ≤ (N₂ : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN2_ge2
              linarith
            calc (T ^ η) ^ (1 - (N₂ : ℤ)) / ((N₂ : ℝ) - 1)
                ≤ (T ^ η) ^ (1 - (N₂ : ℤ)) := div_le_self (zpow_nonneg (by positivity) _) hden
              _ = T ^ (η * (1 - (N₂ : ℝ))) := by
                  rw [← Real.rpow_intCast, ← Real.rpow_mul hTpos.le]; push_cast; rfl
              _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
          nlinarith
  have hnear_bd : ‖∑' j : ℤ, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0‖ ≤
      L₂ * aff_I2 * ∑ j ∈ Jset,
        if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (1 : ℝ) else 0 := by
    have htsum_eq : (∑' j : ℤ, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0) =
        ∑ j ∈ Jset, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0 := by
      refine tsum_eq_sum fun j hj => ite_eq_right_iff.mpr fun hle => (hj (hnear_mem j hle).1).elim
    rw [htsum_eq, Finset.mul_sum]
    calc ‖∑ j ∈ Jset, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0‖
        ≤ ∑ j ∈ Jset, ‖if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Jset, L₂ * aff_I2 *
            (if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : L₂ * |(j : ℝ) - α| ≤ T ^ η
          · have hclose := (hnear_mem j hj).2
            rw [ite_eq_left_iff.mpr (fun hn => (hn hj).elim),
              ite_eq_left_iff.mpr (fun hn => (hn hclose).elim), mul_one]
            dsimp only [F]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL2_pos]
            exact mul_le_mul_of_nonneg_left (aff_norm_fourier_psi2_le _) hL2_pos.le
          · rw [ite_eq_right_iff.mpr (fun h => (hj h).elim), norm_zero]
            have := aff_I2_pos
            split_ifs <;> positivity
  rw [hsplit_F]
  calc ‖(∑' j : ℤ, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0) +
          (∑' j : ℤ, if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0)‖
      ≤ ‖∑' j : ℤ, if L₂ * |(j : ℝ) - α| ≤ T ^ η then F j else 0‖ +
        ‖∑' j : ℤ, if T ^ η < L₂ * |(j : ℝ) - α| then F j else 0‖ := norm_add_le _ _
    _ ≤ _ := by linarith


end
end GMProof
