import Conjectures.Erdos.P1038.Part019L

section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1038
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem densityKernelEnergy_toReal_eq_integral_prod
    (mu : Measure X) (nu : Measure Y) [SFinite mu] [SFinite nu]
    {f : X → ℝ} {g : Y → ℝ} {kernel : X → Y → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hkernel : Measurable (Function.uncurry kernel))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hkernel0 : ∀ x y, 0 ≤ kernel x y) :
    (densityKernelEnergy mu nu f g
        (fun x y ↦ ENNReal.ofReal (kernel x y))).toReal =
      ∫ p : X × Y,
        f p.1 * g p.2 * kernel p.1 p.2 ∂(mu.prod nu) := by
  let integrand : X × Y → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) *
      ENNReal.ofReal (kernel p.1 p.2)
  have hintegrand : Measurable integrand := by
    exact ((hf.comp measurable_fst).ennreal_ofReal.mul
      (hg.comp measurable_snd).ennreal_ofReal).mul hkernel.ennreal_ofReal
  have henergy :
      densityKernelEnergy mu nu f g
          (fun x y ↦ ENNReal.ofReal (kernel x y)) =
        ∫⁻ p : X × Y, integrand p ∂(mu.prod nu) := by
    unfold densityKernelEnergy
    rw [lintegral_prod _ hintegrand.aemeasurable]
  rw [henergy]
  calc
    (∫⁻ p : X × Y, integrand p ∂(mu.prod nu)).toReal =
        ∫ p : X × Y, (integrand p).toReal ∂(mu.prod nu) := by
      symm
      apply integral_toReal hintegrand.aemeasurable
      exact Filter.Eventually.of_forall fun p ↦ by
        simp only [integrand]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top
    _ = ∫ p : X × Y,
          f p.1 * g p.2 * kernel p.1 p.2 ∂(mu.prod nu) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦ by
        simp only [integrand, ENNReal.toReal_mul, ENNReal.toReal_ofReal,
          hf0 p.1, hg0 p.2, hkernel0 p.1 p.2]
theorem integrable_densityKernelProduct_of_ne_top
    (mu : Measure X) (nu : Measure Y) [SFinite mu] [SFinite nu]
    {f : X → ℝ} {g : Y → ℝ} {kernel : X → Y → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hkernel : Measurable (Function.uncurry kernel))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hkernel0 : ∀ x y, 0 ≤ kernel x y)
    (hfinite : densityKernelEnergy mu nu f g
      (fun x y ↦ ENNReal.ofReal (kernel x y)) ≠ ∞) :
    Integrable (fun p : X × Y ↦
      f p.1 * g p.2 * kernel p.1 p.2) (mu.prod nu) := by
  let realIntegrand : X × Y → ℝ := fun p ↦
    f p.1 * g p.2 * kernel p.1 p.2
  have hmeas : Measurable realIntegrand :=
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul hkernel
  have hnonneg : ∀ p, 0 ≤ realIntegrand p := fun p ↦
    mul_nonneg (mul_nonneg (hf0 p.1) (hg0 p.2))
      (hkernel0 p.1 p.2)
  apply (lintegral_ofReal_ne_top_iff_integrable
    hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hnonneg)).mp
  have hproduct :
      (∫⁻ p : X × Y, ENNReal.ofReal (realIntegrand p) ∂(mu.prod nu)) =
        densityKernelEnergy mu nu f g
          (fun x y ↦ ENNReal.ofReal (kernel x y)) := by
    unfold densityKernelEnergy
    let ennIntegrand : X × Y → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) *
        ENNReal.ofReal (kernel p.1 p.2)
    have hennMeas : Measurable ennIntegrand := by
      exact ((hf.comp measurable_fst).ennreal_ofReal.mul
        (hg.comp measurable_snd).ennreal_ofReal).mul
          hkernel.ennreal_ofReal
    calc
      (∫⁻ p : X × Y,
          ENNReal.ofReal (realIntegrand p) ∂(mu.prod nu)) =
          ∫⁻ p : X × Y, ennIntegrand p ∂(mu.prod nu) := by
        apply lintegral_congr
        intro p
        simp only [realIntegrand, ennIntegrand,
          ENNReal.ofReal_mul (hf0 p.1),
          ENNReal.ofReal_mul (mul_nonneg (hf0 p.1) (hg0 p.2))]
      _ = ∫⁻ x : X, ∫⁻ y : Y,
          ENNReal.ofReal (f x) * ENNReal.ofReal (g y) *
            ENNReal.ofReal (kernel x y) ∂nu ∂mu := by
        rw [lintegral_prod _ hennMeas.aemeasurable]
  rw [hproduct]
  exact hfinite
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
theorem integral_angleCircle_prod_eq_interval
    (F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ)
    (hF : Integrable F (volume.prod volume)) :
    (∫ p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)), F p ∂(volume.prod volume)) =
      ∫ theta : ℝ in -Real.pi..Real.pi,
        ∫ phi : ℝ in -Real.pi..Real.pi,
          F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi)))) := by
  rw [integral_prod F hF]
  rw [← AddCircle.intervalIntegral_preimage
    (2 * Real.pi) (-Real.pi)
      (fun x : (AddCircle (2 * Real.pi)) ↦ ∫ y : (AddCircle (2 * Real.pi)), F (x, y))]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  apply intervalIntegral.integral_congr
  intro theta _htheta
  change (∫ y : (AddCircle (2 * Real.pi)), F ((theta : (AddCircle (2 * Real.pi))), y)) =
    ∫ phi : ℝ in -Real.pi..Real.pi,
      F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))
  rw [← AddCircle.intervalIntegral_preimage
    (2 * Real.pi) (-Real.pi) (fun y : (AddCircle (2 * Real.pi)) ↦
      F ((theta : (AddCircle (2 * Real.pi))), y))]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
theorem Integrable.angleCircle_intervalIntegrable
    {F : (AddCircle (2 * Real.pi)) → ℝ} (hF : Integrable F volume) :
    IntervalIntegrable (fun theta : ℝ ↦ F (theta : (AddCircle (2 * Real.pi))))
      volume (-Real.pi) Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith [Real.pi_pos])]
  have hcomp : Integrable (fun theta : ℝ ↦ F (theta : (AddCircle (2 * Real.pi))))
      (volume.restrict
        (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) :=
    ((AddCircle.measurePreserving_mk
      (2 * Real.pi) (-Real.pi)).integrable_comp
        hF.aestronglyMeasurable).mpr hF
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using! hcomp
theorem intervalIntegral_neg_pi_pi_eq_pos_add_reflection
    {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume (-Real.pi) Real.pi) :
    (∫ theta : ℝ in -Real.pi..Real.pi, F theta) =
      (∫ theta : ℝ in 0..Real.pi, F theta) +
        ∫ theta : ℝ in 0..Real.pi, F (-theta) := by
  have hneg : IntervalIntegrable F volume (-Real.pi) 0 :=
    hF.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos]),
        uIcc_of_le (by linarith [Real.pi_pos])]
      exact Icc_subset_Icc le_rfl Real.pi_pos.le)
  have hpos : IntervalIntegrable F volume 0 Real.pi :=
    hF.mono_set (by
      rw [uIcc_of_le Real.pi_pos.le,
        uIcc_of_le (by linarith [Real.pi_pos])]
      exact Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg hpos]
  rw [intervalIntegral.integral_comp_neg]
  abel
def angleCirclePositiveReflectionIntegral
    (F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ) : ℝ :=
  ∫ theta : ℝ in 0..Real.pi,
    ((∫ phi : ℝ in 0..Real.pi,
        F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) +
      ∫ phi : ℝ in 0..Real.pi,
        F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi)))))
theorem integral_angleCircle_prod_eq_two_mul_positive_reflections
    (F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ)
    (hF : Integrable F (volume.prod volume))
    (hsame : ∀ theta phi : ℝ,
      F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), ((-phi : ℝ) : (AddCircle (2 * Real.pi)))) =
        F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi)))))
    (hopposite : ∀ theta phi : ℝ,
      F ((theta : (AddCircle (2 * Real.pi))), ((-phi : ℝ) : (AddCircle (2 * Real.pi)))) =
        F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) :
    (∫ p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)), F p ∂(volume.prod volume)) =
      2 * angleCirclePositiveReflectionIntegral F := by
  have hsectionsCircle : ∀ᵐ x : (AddCircle (2 * Real.pi)) ∂(volume : Measure (AddCircle (2 * Real.pi))),
      Integrable (fun y : (AddCircle (2 * Real.pi)) ↦ F (x, y)) volume :=
    hF.prod_right_ae
  have hsectionsPositiveFundamental :
      ∀ᵐ theta : ℝ ∂((volume : Measure ℝ).restrict
        (Ioc (0 : ℝ) (2 * Real.pi))),
        Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
          F ((theta : (AddCircle (2 * Real.pi))), y)) (volume : Measure (AddCircle (2 * Real.pi))) := by
    have h := (AddCircle.measurePreserving_mk
      (2 * Real.pi) 0).quasiMeasurePreserving.ae
        hsectionsCircle
    simpa only [zero_add] using! h
  have hsectionsPositive :
      ∀ᵐ theta : ℝ ∂((volume : Measure ℝ).restrict
        (Ioc (0 : ℝ) Real.pi)),
        Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
          F ((theta : (AddCircle (2 * Real.pi))), y)) (volume : Measure (AddCircle (2 * Real.pi))) := by
    exact ae_restrict_of_ae_restrict_of_subset (by
      intro theta htheta
      exact ⟨htheta.1, by linarith [htheta.2, Real.pi_pos]⟩)
        hsectionsPositiveFundamental
  have hsectionsNegativeFundamental :
      ∀ᵐ theta : ℝ ∂((volume : Measure ℝ).restrict
        (Ioc (-2 * Real.pi) 0)),
        Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
          F ((theta : (AddCircle (2 * Real.pi))), y)) (volume : Measure (AddCircle (2 * Real.pi))) := by
    have h := (AddCircle.measurePreserving_mk
      (2 * Real.pi) (-2 * Real.pi)).quasiMeasurePreserving.ae
        hsectionsCircle
    simpa only [show -2 * Real.pi + 2 * Real.pi = 0 by ring] using! h
  have hnegMaps : MapsTo (fun theta : ℝ ↦ -theta)
      (Ioc (0 : ℝ) Real.pi) (Ioc (-2 * Real.pi) 0) := by
    intro theta htheta
    exact ⟨by linarith [htheta.2, Real.pi_pos], by linarith [htheta.1]⟩
  have hsectionsNegative :
      ∀ᵐ theta : ℝ ∂((volume : Measure ℝ).restrict
        (Ioc (0 : ℝ) Real.pi)),
        Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
          F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), y))
            (volume : Measure (AddCircle (2 * Real.pi))) := by
    exact ((Measure.measurePreserving_neg
      (volume : Measure ℝ)).quasiMeasurePreserving.restrict
        hnegMaps).ae hsectionsNegativeFundamental
  have hsplitSection (theta : ℝ)
      (hsection : Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
        F ((theta : (AddCircle (2 * Real.pi))), y)) (volume : Measure (AddCircle (2 * Real.pi)))) :
      (∫ y : (AddCircle (2 * Real.pi)), F ((theta : (AddCircle (2 * Real.pi))), y)) =
        (∫ phi : ℝ in 0..Real.pi,
          F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) +
        ∫ phi : ℝ in 0..Real.pi,
          F ((theta : (AddCircle (2 * Real.pi))), ((-phi : ℝ) : (AddCircle (2 * Real.pi)))) := by
    rw [← AddCircle.intervalIntegral_preimage
      (2 * Real.pi) (-Real.pi) (fun y : (AddCircle (2 * Real.pi)) ↦
        F ((theta : (AddCircle (2 * Real.pi))), y))]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact intervalIntegral_neg_pi_pi_eq_pos_add_reflection
      (Integrable.angleCircle_intervalIntegrable hsection)
  have houter : Integrable
      (fun x : (AddCircle (2 * Real.pi)) ↦ ∫ y : (AddCircle (2 * Real.pi)), F (x, y))
        (volume : Measure (AddCircle (2 * Real.pi))) :=
    hF.integral_prod_left
  have hfirst :
      (∫ theta : ℝ in 0..Real.pi,
          ∫ y : (AddCircle (2 * Real.pi)), F ((theta : (AddCircle (2 * Real.pi))), y)) =
        ∫ theta : ℝ in 0..Real.pi,
          ((∫ phi : ℝ in 0..Real.pi,
              F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) +
            ∫ phi : ℝ in 0..Real.pi,
              F (((-theta : ℝ) : (AddCircle (2 * Real.pi))),
                (phi : (AddCircle (2 * Real.pi))))) := by
    apply intervalIntegral.integral_congr_ae_restrict
    have hsectionsPositive' :
        ∀ᵐ theta : ℝ ∂(volume : Measure ℝ).restrict
          (uIoc (0 : ℝ) Real.pi),
          Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
            F ((theta : (AddCircle (2 * Real.pi))), y)) (volume : Measure (AddCircle (2 * Real.pi))) := by
      simpa only [uIoc_of_le Real.pi_pos.le] using! hsectionsPositive
    filter_upwards [hsectionsPositive'] with theta htheta
    rw [hsplitSection theta htheta]
    congr 1
    apply intervalIntegral.integral_congr
    intro phi _hphi
    exact hopposite theta phi
  have hsecond :
      (∫ theta : ℝ in 0..Real.pi,
          ∫ y : (AddCircle (2 * Real.pi)),
            F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), y)) =
        ∫ theta : ℝ in 0..Real.pi,
          ((∫ phi : ℝ in 0..Real.pi,
              F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) +
            ∫ phi : ℝ in 0..Real.pi,
              F (((-theta : ℝ) : (AddCircle (2 * Real.pi))),
                (phi : (AddCircle (2 * Real.pi))))) := by
    apply intervalIntegral.integral_congr_ae_restrict
    have hsectionsNegative' :
        ∀ᵐ theta : ℝ ∂(volume : Measure ℝ).restrict
          (uIoc (0 : ℝ) Real.pi),
          Integrable (fun y : (AddCircle (2 * Real.pi)) ↦
            F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), y))
              (volume : Measure (AddCircle (2 * Real.pi))) := by
      simpa only [uIoc_of_le Real.pi_pos.le] using! hsectionsNegative
    filter_upwards [hsectionsNegative'] with theta htheta
    have hsplit := hsplitSection (-theta) htheta
    rw [hsplit]
    have hsameIntegral :
        (∫ phi : ℝ in 0..Real.pi,
            F (((-theta : ℝ) : (AddCircle (2 * Real.pi))),
              ((-phi : ℝ) : (AddCircle (2 * Real.pi))))) =
          ∫ phi : ℝ in 0..Real.pi,
            F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi)))) := by
      apply intervalIntegral.integral_congr
      intro phi _hphi
      exact hsame theta phi
    rw [hsameIntegral]
    abel
  calc
    (∫ p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)), F p ∂(volume.prod volume)) =
        ∫ x : (AddCircle (2 * Real.pi)), ∫ y : (AddCircle (2 * Real.pi)), F (x, y) :=
      integral_prod F hF
    _ = ∫ theta : ℝ in -Real.pi..Real.pi,
          ∫ y : (AddCircle (2 * Real.pi)), F ((theta : (AddCircle (2 * Real.pi))), y) := by
      rw [← AddCircle.intervalIntegral_preimage
        (2 * Real.pi) (-Real.pi)
          (fun x : (AddCircle (2 * Real.pi)) ↦ ∫ y : (AddCircle (2 * Real.pi)), F (x, y))]
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    _ = (∫ theta : ℝ in 0..Real.pi,
          ∫ y : (AddCircle (2 * Real.pi)), F ((theta : (AddCircle (2 * Real.pi))), y)) +
        ∫ theta : ℝ in 0..Real.pi,
          ∫ y : (AddCircle (2 * Real.pi)),
            F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), y) := by
      exact intervalIntegral_neg_pi_pi_eq_pos_add_reflection
        (Integrable.angleCircle_intervalIntegrable houter)
    _ = 2 * angleCirclePositiveReflectionIntegral F := by
      unfold angleCirclePositiveReflectionIntegral
      rw [hfirst, hsecond]
      ring
theorem circleDensityLogDeficit_toReal_eq_integral_prod
    {f g : (AddCircle (2 * Real.pi)) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    (circleDensityLogDeficit f g).toReal =
      ∫ p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)),
        f p.1 * g p.2 * circleLogDeficitAt p.1 p.2
          ∂(volume.prod volume) := by
  unfold circleDensityLogDeficit
  apply densityKernelEnergy_toReal_eq_integral_prod volume volume
    hf hg
  · unfold circleLogDeficitAt
    fun_prop
  · exact hf0
  · exact hg0
  · exact circleLogDeficitAt_nonneg
theorem integrable_circleDensityLogDeficit_product_of_ne_top
    {f g : (AddCircle (2 * Real.pi)) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hfinite : circleDensityLogDeficit f g ≠ ∞) :
    Integrable (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
      f p.1 * g p.2 * circleLogDeficitAt p.1 p.2)
        (volume.prod volume) := by
  unfold circleDensityLogDeficit at hfinite
  apply integrable_densityKernelProduct_of_ne_top volume volume
    hf hg _ hf0 hg0 circleLogDeficitAt_nonneg hfinite
  unfold circleLogDeficitAt
  fun_prop
end
end Erdos1038
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private lemma intervalIntegral_indicator_Icc_nested
    {f : ℝ → ℝ} {a c d b : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ x : ℝ in a..b, (Icc c d).indicator f x) =
      ∫ x : ℝ in c..d, f x := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hcd]
  have hμab : (volume : Measure ℝ).restrict (Ioc a b) =
      volume.restrict (Icc a b) :=
    Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  have hμcd : (volume : Measure ℝ).restrict (Ioc c d) =
      volume.restrict (Icc c d) :=
    Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  rw [hμab, hμcd, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  rw [inter_eq_left.mpr (Icc_subset_Icc hac hdb)]
private lemma circleIntervalRadialDensity_neg
    (density : ℝ → ℝ) (left right : ℝ) (z : (AddCircle (2 * Real.pi))) :
    circleIntervalRadialDensity density left right (-z) =
      circleIntervalRadialDensity density left right z := by
  unfold circleIntervalRadialDensity
  have hdist : dist (-z) (0 : (AddCircle (2 * Real.pi))) = dist z 0 := by
    simpa only [neg_zero] using! (dist_neg_neg z (0 : (AddCircle (2 * Real.pi))))
  rw [hdist]
private lemma circleIntervalRadialDensity_coe
    (density : ℝ → ℝ) (left right : ℝ)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi) :
    circleIntervalRadialDensity density left right (theta : (AddCircle (2 * Real.pi))) =
      (Icc left right).indicator density theta := by
  have habs : |theta - 0| ≤ Real.pi := by
    simpa only [sub_zero, abs_of_nonneg htheta.1] using! htheta.2
  have hdist : dist (theta : (AddCircle (2 * Real.pi))) (0 : (AddCircle (2 * Real.pi))) = theta := by
    simpa only [sub_zero, abs_of_nonneg htheta.1] using!
      (addCircle_dist_coe_coe_eq_abs_sub (theta := theta) (phi := 0) habs)
  unfold circleIntervalRadialDensity
  rw [hdist]
private lemma circleIntervalRadialDensity_neg_coe
    (density : ℝ → ℝ) (left right : ℝ)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi) :
    circleIntervalRadialDensity density left right
        ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
      (Icc left right).indicator density theta := by
  rw [show ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
      -((theta : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg]]
  rw [circleIntervalRadialDensity_neg,
    circleIntervalRadialDensity_coe density left right htheta]
private theorem integrable_positive_square_of_integrable_angleCircle
    {F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ}
    (hF : Integrable F (volume.prod volume))
    {left right : ℝ} (hleft : 0 ≤ left)
    (hle : left ≤ right) (hright : right ≤ Real.pi) :
    Integrable
      (fun p : ℝ × ℝ ↦
        F ((p.1 : (AddCircle (2 * Real.pi))), (p.2 : (AddCircle (2 * Real.pi)))))
      ((volume.restrict (Ioc left right)).prod
        (volume.restrict (Ioc left right))) := by
  have hfundamental :
      Integrable
        (fun p : ℝ × ℝ ↦
          F ((p.1 : (AddCircle (2 * Real.pi))), (p.2 : (AddCircle (2 * Real.pi)))))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    have hmap := MeasurePreserving.prod
      (AddCircle.measurePreserving_mk (2 * Real.pi) 0)
      (AddCircle.measurePreserving_mk (2 * Real.pi) 0)
    have hpull := (hmap.integrable_comp hF.aestronglyMeasurable).2 hF
    simpa only [zero_add, Function.comp_apply, Prod.map_apply] using! hpull
  apply hfundamental.mono_measure
  rw [Measure.prod_restrict, Measure.prod_restrict]
  apply Measure.restrict_mono _ le_rfl
  apply Set.prod_mono <;> intro theta htheta
  · exact ⟨hleft.trans_lt htheta.1, by
      linarith [htheta.2, hright, Real.pi_pos]⟩
  · exact ⟨hleft.trans_lt htheta.1, by
      linarith [htheta.2, hright, Real.pi_pos]⟩
private theorem platformCircleDeficit_toReal_eq_reflectedInterval
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    (circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right)).toReal =
      2 * ∫ theta : ℝ in left..right,
        platformNormalizedAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          ((∫ phi : ℝ in left..right,
              platformNormalizedReferenceDensity k a phi *
                circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                  (phi : (AddCircle (2 * Real.pi)))) +
            ∫ phi : ℝ in left..right,
              platformNormalizedReferenceDensity k a phi *
                circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                  (phi : (AddCircle (2 * Real.pi)))) := by
  let f : (AddCircle (2 * Real.pi)) → ℝ :=
    platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right
  let g : (AddCircle (2 * Real.pi)) → ℝ :=
    platformReferenceCircleDensity k a left right
  let F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ := fun p ↦
    f p.1 * g p.2 * circleLogDeficitAt p.1 p.2
  let A : ℝ → ℝ := platformNormalizedReferenceDensity k a
  let B : ℝ → ℝ := platformNormalizedAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  have hf : Measurable f :=
    measurable_platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right
  have hg : Measurable g :=
    measurable_platformReferenceCircleDensity k a left right
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦
    (platformAdjointCircleDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hright z).1
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦
    (platformReferenceCircleDensity_mem_Icc
      hk ha ha2.le hthreshold hleft hright z).1
  have hfinite : circleDensityLogDeficit g f ≠ ∞ :=
    platformCircleDensity_logDeficit_ne_top hk ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus hleft hle hright
  have hfiniteSwap : circleDensityLogDeficit f g ≠ ∞ := by
    rw [circleDensityLogDeficit_comm hf hg]
    exact hfinite
  have hFint : Integrable F (volume.prod volume) := by
    exact integrable_circleDensityLogDeficit_product_of_ne_top
      hf hg hf0 hg0 hfiniteSwap
  have hfneg (z : (AddCircle (2 * Real.pi))) : f (-z) = f z := by
    exact circleIntervalRadialDensity_neg _ _ _ z
  have hgneg (z : (AddCircle (2 * Real.pi))) : g (-z) = g z := by
    exact circleIntervalRadialDensity_neg _ _ _ z
  have hsame : ∀ theta phi : ℝ,
      F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), ((-phi : ℝ) : (AddCircle (2 * Real.pi)))) =
        F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi)))) := by
    intro theta phi
    dsimp only [F]
    rw [show ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
        -((theta : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg],
      show ((-phi : ℝ) : (AddCircle (2 * Real.pi))) =
        -((phi : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg],
      hfneg, hgneg, circleLogDeficitAt_neg_neg]
  have hopposite : ∀ theta phi : ℝ,
      F ((theta : (AddCircle (2 * Real.pi))), ((-phi : ℝ) : (AddCircle (2 * Real.pi)))) =
        F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi)))) := by
    intro theta phi
    dsimp only [F]
    rw [show ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
        -((theta : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg],
      show ((-phi : ℝ) : (AddCircle (2 * Real.pi))) =
        -((phi : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg],
      hfneg, hgneg]
    exact congrArg (fun t ↦ f (theta : (AddCircle (2 * Real.pi))) *
      g (phi : (AddCircle (2 * Real.pi))) * t)
        (by
          simpa only [AddCircle.coe_neg, neg_neg] using!
            (circleLogDeficitAt_neg_neg
              (theta : (AddCircle (2 * Real.pi))) ((-phi : ℝ) : (AddCircle (2 * Real.pi)))).symm)
  have hreflect := integral_angleCircle_prod_eq_two_mul_positive_reflections
    F hFint hsame hopposite
  have hdeficitReal :
      (circleDensityLogDeficit f g).toReal =
        ∫ p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)), F p ∂(volume.prod volume) := by
    exact circleDensityLogDeficit_toReal_eq_integral_prod
      hf hg hf0 hg0
  rw [circleDensityLogDeficit_comm hg hf, hdeficitReal, hreflect]
  congr 1
  calc
    (∫ theta : ℝ in 0..Real.pi,
        ((∫ phi : ℝ in 0..Real.pi,
            F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) +
          ∫ phi : ℝ in 0..Real.pi,
            F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) =
        ∫ theta : ℝ in 0..Real.pi,
          ((Icc left right).indicator
            (fun theta ↦ B theta *
              ((∫ phi : ℝ in left..right,
                  A phi * circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                    (phi : (AddCircle (2 * Real.pi)))) +
                ∫ phi : ℝ in left..right,
                  A phi * circleLogDeficitAt
                    ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                    (phi : (AddCircle (2 * Real.pi))))) theta)) := by
      apply intervalIntegral.integral_congr
      intro theta htheta
      rw [uIcc_of_le Real.pi_pos.le] at htheta
      have hfpos : f (theta : (AddCircle (2 * Real.pi))) =
          (Icc left right).indicator B theta := by
        exact circleIntervalRadialDensity_coe B left right htheta
      have hfnegTheta : f ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
          (Icc left right).indicator B theta := by
        exact circleIntervalRadialDensity_neg_coe B left right htheta
      have hinnerSame :
          (∫ phi : ℝ in 0..Real.pi,
              F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) =
            (Icc left right).indicator B theta *
              ∫ phi : ℝ in left..right,
                A phi * circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                  (phi : (AddCircle (2 * Real.pi))) := by
        calc
          (∫ phi : ℝ in 0..Real.pi,
              F ((theta : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) =
              ∫ phi : ℝ in 0..Real.pi,
                (Icc left right).indicator B theta *
                  (Icc left right).indicator
                    (fun phi ↦ A phi *
                      circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                        (phi : (AddCircle (2 * Real.pi)))) phi := by
            apply intervalIntegral.integral_congr
            intro phi hphi
            rw [uIcc_of_le Real.pi_pos.le] at hphi
            have hgpos : g (phi : (AddCircle (2 * Real.pi))) =
                (Icc left right).indicator A phi := by
              exact circleIntervalRadialDensity_coe A left right hphi
            dsimp only [F]
            rw [hfpos, hgpos]
            by_cases hmem : phi ∈ Icc left right <;>
              simp [indicator_of_mem, indicator_of_notMem, hmem, mul_assoc]
          _ = (Icc left right).indicator B theta *
              ∫ phi : ℝ in 0..Real.pi,
                (Icc left right).indicator
                  (fun phi ↦ A phi *
                    circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                      (phi : (AddCircle (2 * Real.pi)))) phi := by
            rw [intervalIntegral.integral_const_mul]
          _ = (Icc left right).indicator B theta *
              ∫ phi : ℝ in left..right,
                A phi * circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                  (phi : (AddCircle (2 * Real.pi))) := by
            rw [intervalIntegral_indicator_Icc_nested hleft hle hright]
      have hinnerOpposite :
          (∫ phi : ℝ in 0..Real.pi,
              F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) =
            (Icc left right).indicator B theta *
              ∫ phi : ℝ in left..right,
                A phi * circleLogDeficitAt
                  ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) := by
        calc
          (∫ phi : ℝ in 0..Real.pi,
              F (((-theta : ℝ) : (AddCircle (2 * Real.pi))), (phi : (AddCircle (2 * Real.pi))))) =
              ∫ phi : ℝ in 0..Real.pi,
                (Icc left right).indicator B theta *
                  (Icc left right).indicator
                    (fun phi ↦ A phi * circleLogDeficitAt
                      ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                        (phi : (AddCircle (2 * Real.pi)))) phi := by
            apply intervalIntegral.integral_congr
            intro phi hphi
            rw [uIcc_of_le Real.pi_pos.le] at hphi
            have hgpos : g (phi : (AddCircle (2 * Real.pi))) =
                (Icc left right).indicator A phi := by
              exact circleIntervalRadialDensity_coe A left right hphi
            dsimp only [F]
            rw [hfnegTheta, hgpos]
            by_cases hmem : phi ∈ Icc left right <;>
              simp [indicator_of_mem, indicator_of_notMem, hmem, mul_assoc]
          _ = (Icc left right).indicator B theta *
              ∫ phi : ℝ in 0..Real.pi,
                (Icc left right).indicator
                  (fun phi ↦ A phi * circleLogDeficitAt
                    ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                      (phi : (AddCircle (2 * Real.pi)))) phi := by
            rw [intervalIntegral.integral_const_mul]
          _ = (Icc left right).indicator B theta *
              ∫ phi : ℝ in left..right,
                A phi * circleLogDeficitAt
                  ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) := by
            rw [intervalIntegral_indicator_Icc_nested hleft hle hright]
      simp only
      rw [hinnerSame, hinnerOpposite]
      by_cases hmem : theta ∈ Icc left right <;>
        simp [indicator_of_mem, indicator_of_notMem, hmem]
      ring
    _ = ∫ theta : ℝ in left..right,
        B theta *
          ((∫ phi : ℝ in left..right,
              A phi * circleLogDeficitAt (theta : (AddCircle (2 * Real.pi)))
                (phi : (AddCircle (2 * Real.pi)))) +
            ∫ phi : ℝ in left..right,
              A phi * circleLogDeficitAt
                ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                (phi : (AddCircle (2 * Real.pi)))) := by
      exact intervalIntegral_indicator_Icc_nested hleft hle hright
private theorem platformNormalizedAngularLogIntegral_eq
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    (∫ theta : ℝ in left..right,
        platformNormalizedAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          ∫ phi : ℝ in left..right,
            platformNormalizedReferenceDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|) =
      platformReferenceCircleRadius k a left right *
        platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right *
        platformNormalizedCircleLogEnergy
          k a xMinus xPlus sigmaMinus sigmaPlus left right := by
  let f : (AddCircle (2 * Real.pi)) → ℝ :=
    platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right
  let g : (AddCircle (2 * Real.pi)) → ℝ :=
    platformReferenceCircleDensity k a left right
  let F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ := fun p ↦
    f p.1 * g p.2 * circleLogDeficitAt p.1 p.2
  let A : ℝ → ℝ := platformNormalizedReferenceDensity k a
  let B : ℝ → ℝ := platformNormalizedAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  let C : ℝ := Real.log (platformCapacity a) + 2 * Real.log 2
  let DS : ℝ × ℝ → ℝ := fun p ↦
    B p.1 * A p.2 *
      circleLogDeficitAt (p.1 : (AddCircle (2 * Real.pi))) (p.2 : (AddCircle (2 * Real.pi)))
  let DO : ℝ × ℝ → ℝ := fun p ↦
    B p.1 * A p.2 *
      circleLogDeficitAt ((-p.1 : ℝ) : (AddCircle (2 * Real.pi))) (p.2 : (AddCircle (2 * Real.pi)))
  let L : ℝ × ℝ → ℝ := fun p ↦
    B p.1 * A p.2 *
      Real.log |platformAngularDistance a p.1 -
        platformAngularDistance a p.2|
  let mu : Measure ℝ := volume.restrict (Ioc left right)
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have hf : Measurable f :=
    measurable_platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right
  have hg : Measurable g :=
    measurable_platformReferenceCircleDensity k a left right
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦
    (platformAdjointCircleDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hright z).1
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦
    (platformReferenceCircleDensity_mem_Icc
      hk0 ha ha2.le hthreshold hleft hright z).1
  have hfinite : circleDensityLogDeficit f g ≠ ∞ := by
    rw [circleDensityLogDeficit_comm hf hg]
    exact platformCircleDensity_logDeficit_ne_top hk0 ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus hleft hlt.le hright
  have hF : Integrable F (volume.prod volume) :=
    integrable_circleDensityLogDeficit_product_of_ne_top
      hf hg hf0 hg0 hfinite
  have hFnegative : Integrable
      (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦ F (-p.1, p.2))
        (volume.prod volume) := by
    have hmap := MeasurePreserving.prod
      (Measure.measurePreserving_neg (volume : Measure (AddCircle (2 * Real.pi))))
      (MeasurePreserving.id (volume : Measure (AddCircle (2 * Real.pi))))
    have hpull := (hmap.integrable_comp hF.aestronglyMeasurable).2 hF
    simpa only [Function.comp_apply, Prod.map_apply, id_eq] using! hpull
  have hDSpull := integrable_positive_square_of_integrable_angleCircle
    hF hleft hlt.le hright
  have hDOpull := integrable_positive_square_of_integrable_angleCircle
    hFnegative hleft hlt.le hright
  have hDS : Integrable DS (mu.prod mu) := by
    apply hDSpull.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hp1 : p.1 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.1.1.le, hp.1.2.trans hright⟩
    have hp2 : p.2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.2.1.le, hp.2.2.trans hright⟩
    have hpmem1 : p.1 ∈ Icc left right := ⟨hp.1.1.le, hp.1.2⟩
    have hpmem2 : p.2 ∈ Icc left right := ⟨hp.2.1.le, hp.2.2⟩
    have hfcoe : f (p.1 : (AddCircle (2 * Real.pi))) = B p.1 := by
      dsimp only [f, B, platformAdjointCircleDensity]
      rw [circleIntervalRadialDensity_coe _ _ _ hp1,
        indicator_of_mem hpmem1]
    have hgcoe : g (p.2 : (AddCircle (2 * Real.pi))) = A p.2 := by
      dsimp only [g, A, platformReferenceCircleDensity]
      rw [circleIntervalRadialDensity_coe _ _ _ hp2,
        indicator_of_mem hpmem2]
    dsimp only [F, DS]
    rw [hfcoe, hgcoe]
  have hDO : Integrable DO (mu.prod mu) := by
    apply hDOpull.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hp1 : p.1 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.1.1.le, hp.1.2.trans hright⟩
    have hp2 : p.2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.2.1.le, hp.2.2.trans hright⟩
    have hpmem1 : p.1 ∈ Icc left right := ⟨hp.1.1.le, hp.1.2⟩
    have hpmem2 : p.2 ∈ Icc left right := ⟨hp.2.1.le, hp.2.2⟩
    have hfcoe : f (-((p.1 : ℝ) : (AddCircle (2 * Real.pi)))) = B p.1 := by
      rw [← show ((-p.1 : ℝ) : (AddCircle (2 * Real.pi))) =
        -((p.1 : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg]]
      dsimp only [f, B, platformAdjointCircleDensity]
      rw [circleIntervalRadialDensity_neg_coe _ _ _ hp1,
        indicator_of_mem hpmem1]
    have hgcoe : g (p.2 : (AddCircle (2 * Real.pi))) = A p.2 := by
      dsimp only [g, A, platformReferenceCircleDensity]
      rw [circleIntervalRadialDensity_coe _ _ _ hp2,
        indicator_of_mem hpmem2]
    dsimp only [F, DO]
    rw [hfcoe, hgcoe]
    simp only [AddCircle.coe_neg]
  have hsubset : Set.uIcc left right ⊆ Set.uIcc 0 Real.pi := by
    rw [uIcc_of_le hlt.le, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleft hright
  have hA : Integrable A mu := by
    have hAinterval :=
      (intervalIntegrable_platformNormalizedReferenceDensity
        k ha ha2.le).mono_set hsubset
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le] at hAinterval
    simpa only [A, mu] using! hAinterval
  have hB : Integrable B mu := by
    have hBinterval :=
      (intervalIntegrable_platformNormalizedAdjointDensity
        (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hxMinus hxPlus ha2).mono_set hsubset
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le] at hBinterval
    simpa only [B, mu] using! hBinterval
  have hAB : Integrable (fun p : ℝ × ℝ ↦ B p.1 * A p.2)
      (mu.prod mu) := hB.mul_prod hA
  have hconstant : Integrable
      (fun p : ℝ × ℝ ↦ C * (B p.1 * A p.2))
      (mu.prod mu) := hAB.const_mul C
  have hfstPi : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.1 ≠ Real.pi := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst measurable_const).compl)).2
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) Real.pi]
      with theta htheta
    exact Filter.Eventually.of_forall fun _phi ↦ htheta
  have hsndPi : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.2 ≠ Real.pi := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_snd measurable_const).compl)).2
    exact Filter.Eventually.of_forall fun _theta ↦
      Measure.ae_ne (volume : Measure ℝ) Real.pi
  have hdiagonal : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).2
    filter_upwards with theta
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) theta]
      with phi hphi
    exact hphi.symm
  have hpointwise : L =ᵐ[mu.prod mu]
      fun p ↦ C * (B p.1 * A p.2) - DS p - DO p := by
    change L =ᵐ[
      (volume.restrict (Ioc left right)).prod
        (volume.restrict (Ioc left right))] _
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
        (measurableSet_Ioc.prod measurableSet_Ioc),
      ae_restrict_of_ae hfstPi, ae_restrict_of_ae hsndPi,
      ae_restrict_of_ae hdiagonal] with p hp hfst h_snd hne
    have hp1 : p.1 ∈ Ioo (0 : ℝ) Real.pi := by
      exact ⟨hleft.trans_lt hp.1.1,
        lt_of_le_of_ne (hp.1.2.trans hright) hfst⟩
    have hp2 : p.2 ∈ Ioo (0 : ℝ) Real.pi := by
      exact ⟨hleft.trans_lt hp.2.1,
        lt_of_le_of_ne (hp.2.2.trans hright) h_snd⟩
    have hkernel :=
      log_abs_platformAngularDistance_sub_eq_circleDeficits
        ha2 hp1 hp2 hne
    dsimp only [L, C, DS, DO]
    rw [hkernel]
    ring
  have hL : Integrable L (mu.prod mu) :=
    ((hconstant.sub hDS).sub hDO).congr hpointwise.symm
  have hDSsection :
      (fun theta ↦ ∫ phi, DS (theta, phi) ∂mu) =ᵐ[mu]
        fun theta ↦ B theta * ∫ phi, A phi *
          circleLogDeficitAt (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) ∂mu := by
    exact Filter.Eventually.of_forall fun theta ↦ by
      calc
        (∫ phi, DS (theta, phi) ∂mu) =
            ∫ phi, B theta *
              (A phi * circleLogDeficitAt
                (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi)))) ∂mu := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun phi ↦ by
            dsimp only [DS]
            ring
        _ = B theta * ∫ phi, A phi *
              circleLogDeficitAt
                (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) ∂mu := by
          rw [integral_const_mul]
  have hDOsection :
      (fun theta ↦ ∫ phi, DO (theta, phi) ∂mu) =ᵐ[mu]
        fun theta ↦ B theta * ∫ phi, A phi *
          circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
            (phi : (AddCircle (2 * Real.pi))) ∂mu := by
    exact Filter.Eventually.of_forall fun theta ↦ by
      calc
        (∫ phi, DO (theta, phi) ∂mu) =
            ∫ phi, B theta *
              (A phi * circleLogDeficitAt
                ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi)))) ∂mu := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun phi ↦ by
            dsimp only [DO]
            ring
        _ = B theta * ∫ phi, A phi *
              circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                (phi : (AddCircle (2 * Real.pi))) ∂mu := by
          rw [integral_const_mul]
  have hDSouter : Integrable
      (fun theta ↦ B theta * ∫ phi, A phi *
        circleLogDeficitAt (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) ∂mu)
      mu := hDS.integral_prod_left.congr hDSsection
  have hDOouter : Integrable
      (fun theta ↦ B theta * ∫ phi, A phi *
        circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
          (phi : (AddCircle (2 * Real.pi))) ∂mu)
      mu := hDO.integral_prod_left.congr hDOsection
  have hDSouterInterval : IntervalIntegrable
      (fun theta ↦ B theta * ∫ phi : ℝ in left..right,
        A phi * circleLogDeficitAt
          (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))))
      volume left right := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
    simpa only [mu, intervalIntegral.integral_of_le hlt.le] using! hDSouter
  have hDOouterInterval : IntervalIntegrable
      (fun theta ↦ B theta * ∫ phi : ℝ in left..right,
        A phi * circleLogDeficitAt
          ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))))
      volume left right := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
    simpa only [mu, intervalIntegral.integral_of_le hlt.le] using! hDOouter
  have hDSiter :
      (∫ theta : ℝ in left..right, B theta *
          ∫ phi : ℝ in left..right, A phi *
            circleLogDeficitAt
              (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi)))) =
        ∫ p, DS p ∂(mu.prod mu) := by
    simp only [intervalIntegral.integral_of_le hlt.le]
    change (∫ theta, B theta * ∫ phi, A phi *
        circleLogDeficitAt
          (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) ∂mu ∂mu) = _
    calc
      _ = ∫ theta, ∫ phi, DS (theta, phi) ∂mu ∂mu :=
        integral_congr_ae hDSsection.symm
      _ = _ := integral_integral hDS
  have hDOiter :
      (∫ theta : ℝ in left..right, B theta *
          ∫ phi : ℝ in left..right, A phi *
            circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
              (phi : (AddCircle (2 * Real.pi)))) =
        ∫ p, DO p ∂(mu.prod mu) := by
    simp only [intervalIntegral.integral_of_le hlt.le]
    change (∫ theta, B theta * ∫ phi, A phi *
        circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
          (phi : (AddCircle (2 * Real.pi))) ∂mu ∂mu) = _
    calc
      _ = ∫ theta, ∫ phi, DO (theta, phi) ∂mu ∂mu :=
        integral_congr_ae hDOsection.symm
      _ = _ := integral_integral hDO
  have hdeficit := platformCircleDeficit_toReal_eq_reflectedInterval
    hk0 ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hlt.le hright
  have hdeficitProducts :
      (circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right)).toReal =
        2 * ((∫ p, DS p ∂(mu.prod mu)) +
          ∫ p, DO p ∂(mu.prod mu)) := by
    calc
      _ = 2 * ∫ theta : ℝ in left..right, B theta *
            ((∫ phi : ℝ in left..right, A phi *
                circleLogDeficitAt
                  (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi)))) +
              ∫ phi : ℝ in left..right, A phi *
                circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                  (phi : (AddCircle (2 * Real.pi)))) := by
        simpa only [A, B] using! hdeficit
      _ = 2 *
          ((∫ theta : ℝ in left..right, B theta *
              ∫ phi : ℝ in left..right, A phi *
                circleLogDeficitAt
                  (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi)))) +
            ∫ theta : ℝ in left..right, B theta *
              ∫ phi : ℝ in left..right, A phi *
                circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
                  (phi : (AddCircle (2 * Real.pi)))) := by
        congr 1
        rw [← intervalIntegral.integral_add
          hDSouterInterval hDOouterInterval]
        apply intervalIntegral.integral_congr
        intro theta _htheta
        ring
      _ = _ := by rw [hDSiter, hDOiter]
  have hLsection :
      (fun theta ↦ ∫ phi, L (theta, phi) ∂mu) =ᵐ[mu]
        fun theta ↦ B theta * ∫ phi, A phi *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi| ∂mu := by
    exact Filter.Eventually.of_forall fun theta ↦ by
      calc
        (∫ phi, L (theta, phi) ∂mu) =
            ∫ phi, B theta *
              (A phi * Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|) ∂mu := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun phi ↦ by
            dsimp only [L]
            ring
        _ = B theta * ∫ phi, A phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi| ∂mu := by
          rw [integral_const_mul]
  have hLiterate :
      (∫ theta : ℝ in left..right, B theta *
          ∫ phi : ℝ in left..right, A phi *
            Real.log |platformAngularDistance a theta -
              platformAngularDistance a phi|) =
        ∫ p, L p ∂(mu.prod mu) := by
    simp only [intervalIntegral.integral_of_le hlt.le]
    change (∫ theta, B theta * ∫ phi, A phi *
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi| ∂mu ∂mu) = _
    calc
      _ = ∫ theta, ∫ phi, L (theta, phi) ∂mu ∂mu :=
        integral_congr_ae hLsection.symm
      _ = _ := integral_integral hL
  have hLintegral :
      (∫ p, L p ∂(mu.prod mu)) =
        C * ((∫ theta, B theta ∂mu) * ∫ phi, A phi ∂mu) -
          (∫ p, DS p ∂(mu.prod mu)) -
          ∫ p, DO p ∂(mu.prod mu) := by
    calc
      _ = ∫ p, ((fun q : ℝ × ℝ ↦ C * (B q.1 * A q.2)) - DS - DO) p
            ∂(mu.prod mu) := integral_congr_ae hpointwise
      _ = (∫ p, ((fun q : ℝ × ℝ ↦ C * (B q.1 * A q.2)) - DS) p
              ∂(mu.prod mu)) - ∫ p, DO p ∂(mu.prod mu) :=
        integral_sub (hconstant.sub hDS) hDO
      _ = ((∫ p, C * (B p.1 * A p.2) ∂(mu.prod mu)) -
            ∫ p, DS p ∂(mu.prod mu)) -
            ∫ p, DO p ∂(mu.prod mu) := by
        apply congrArg (fun t ↦ t - ∫ p, DO p ∂(mu.prod mu))
        exact integral_sub hconstant hDS
      _ = _ := by rw [integral_const_mul, integral_prod_mul]
  have hAmass : (∫ phi, A phi ∂mu) =
      platformReferenceCircleRadius k a left right := by
    simp only [A, mu, platformReferenceCircleRadius,
      intervalIntegral.integral_of_le hlt.le]
  have hBmass : (∫ theta, B theta ∂mu) =
      platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right := by
    simp only [B, mu, platformAdjointCircleRadius,
      intervalIntegral.integral_of_le hlt.le]
  have hQ : 0 < platformReferenceCircleRadius k a left right :=
    platformReferenceCircleRadius_pos hk ha ha2 hthreshold
      hleft hlt hright
  have hR : 0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right :=
    platformAdjointCircleRadius_pos hxMinus hxPlus
      hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  change (∫ theta : ℝ in left..right, B theta *
      ∫ phi : ℝ in left..right, A phi *
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi|) = _
  rw [hLiterate, hLintegral, hBmass, hAmass]
  unfold platformNormalizedCircleLogEnergy normalizedCircleLogEnergy
  dsimp only [C]
  rw [hdeficitProducts]
  field_simp [hQ.ne', hR.ne']
  ring
theorem platformDeficitBlockEnergy_eq_angularIntegral
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    platformDeficitBlockEnergy
        k a xMinus xPlus sigmaMinus sigmaPlus left right =
      (1 / Real.pi ^ 2) *
        ∫ theta : ℝ in left..right,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            ∫ phi : ℝ in left..right,
              platformAngularDensity k a phi *
                Real.log |platformAngularDistance a theta -
                  platformAngularDistance a phi| := by
  let A : ℝ → ℝ := platformNormalizedReferenceDensity k a
  let B : ℝ → ℝ := platformNormalizedAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  let api : ℝ := platformAPi k a
  let bpi : ℝ := platformBPi
    a xMinus xPlus sigmaMinus sigmaPlus
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have href (phi : ℝ) :
      platformAngularDensity k a phi = api * A phi := by
    dsimp only [api, A, platformNormalizedReferenceDensity]
    field_simp [(platformAPi_pos hk0 ha ha2.le).ne']
  have hadj (theta : ℝ) :
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta = bpi * B theta := by
    dsimp only [bpi, B, platformNormalizedAdjointDensity]
    field_simp [(platformBPi_pos hxMinus hxPlus
      hsigmaMinus hsigmaPlus ha2).ne']
  have hraw :
      (∫ theta : ℝ in left..right,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            ∫ phi : ℝ in left..right,
              platformAngularDensity k a phi *
                Real.log |platformAngularDistance a theta -
                  platformAngularDistance a phi|) =
        api * bpi *
          ∫ theta : ℝ in left..right, B theta *
            ∫ phi : ℝ in left..right, A phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi| := by
    calc
      _ = ∫ theta : ℝ in left..right, (bpi * B theta) *
            (api * ∫ phi : ℝ in left..right, A phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|) := by
        apply intervalIntegral.integral_congr
        intro theta _htheta
        simp only
        rw [hadj]
        congr 1
        calc
          (∫ phi : ℝ in left..right,
              platformAngularDensity k a phi *
                Real.log |platformAngularDistance a theta -
                  platformAngularDistance a phi|) =
              ∫ phi : ℝ in left..right, api *
                (A phi * Real.log |platformAngularDistance a theta -
                  platformAngularDistance a phi|) := by
            apply intervalIntegral.integral_congr
            intro phi _hphi
            simp only
            rw [href]
            ring
          _ = api * ∫ phi : ℝ in left..right, A phi *
                Real.log |platformAngularDistance a theta -
                  platformAngularDistance a phi| := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ theta : ℝ in left..right, (api * bpi) *
            (B theta * ∫ phi : ℝ in left..right, A phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|) := by
        apply intervalIntegral.integral_congr
        intro theta _htheta
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hnormalized := platformNormalizedAngularLogIntegral_eq
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hlt hright
  unfold platformDeficitBlockEnergy
  rw [platformReferenceIntervalMass_eq_endpoint_mul_radius hk0 ha ha2.le,
    platformAdjointIntervalMass_eq_endpoint_mul_radius
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2]
  change (api * platformReferenceCircleRadius k a left right /
        Real.pi) *
      (bpi * platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right / Real.pi) *
      platformNormalizedCircleLogEnergy
        k a xMinus xPlus sigmaMinus sigmaPlus left right = _
  rw [hraw, hnormalized]
  field_simp [Real.pi_ne_zero]
end
end Erdos1038
end
section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
theorem sum_intervalIntegral_platformResidualBlocks
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 Real.pi) :
    (∑ i, ∫ theta : ℝ in
        platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
        platformResidualBlockRight C k a hk ha ha2 hthreshold i,
        f theta) =
      ∫ theta : ℝ in 0..Real.pi, f theta := by
  let F : Icc (0 : ℝ) 1 → ℝ := fun u ↦
    ∫ theta : ℝ in 0..
      platformReferenceCut k a hk ha ha2 hthreshold u, f theta
  calc
    (∑ i, ∫ theta : ℝ in
        platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
        platformResidualBlockRight C k a hk ha ha2 hthreshold i,
        f theta) =
        ∑ i,
          (F ⟨orderedResidualRightMass C i,
              orderedResidualRightMass_mem_Icc C i⟩ -
            F ⟨orderedResidualLeftMass C i,
              orderedResidualLeftMass_mem_Icc C i⟩) := by
      apply Finset.sum_congr rfl
      intro i _hi
      let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
      let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
      have hleftMem :=
        platformResidualBlockLeft_mem_Icc C k a hk ha ha2 hthreshold i
      have hrightMem :=
        platformResidualBlockRight_mem_Icc C k a hk ha ha2 hthreshold i
      have hleftRight :=
        (platformResidualBlockLeft_lt_right C k a hk ha ha2
          hthreshold i).le
      have hzeroLeft : IntervalIntegrable f volume 0 left := by
        apply hf.mono_set
        rw [uIcc_of_le hleftMem.1, uIcc_of_le Real.pi_pos.le]
        exact Icc_subset_Icc_right hleftMem.2
      have hleftRightInt : IntervalIntegrable f volume left right := by
        apply hf.mono_set
        rw [uIcc_of_le hleftRight, uIcc_of_le Real.pi_pos.le]
        exact Icc_subset_Icc hleftMem.1 hrightMem.2
      change (∫ theta : ℝ in left..right, f theta) =
        (∫ theta : ℝ in 0..right, f theta) -
          ∫ theta : ℝ in 0..left, f theta
      rw [← intervalIntegral.integral_add_adjacent_intervals
        hzeroLeft hleftRightInt]
      ring
    _ = F ⟨1, by constructor <;> norm_num⟩ -
          F ⟨0, by constructor <;> norm_num⟩ :=
      sum_apply_orderedResidualRight_sub_left_Icc C F
    _ = ∫ theta : ℝ in 0..Real.pi, f theta := by
      dsimp only [F]
      rw [platformReferenceCut_one, platformReferenceCut_zero]
      simp
private lemma continuous_platformAngularDensity_for_blockTangent
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    Continuous (platformAngularDensity k a) := by
  have hradius : 0 ≤ platformRadius a := by
    unfold platformRadius
    linarith
  have hdistance : Continuous (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hdistancePos (theta : ℝ) :
      0 < platformAngularDistance a theta := by
    have hcos := Real.cos_le_one theta
    have hmul : platformRadius a * Real.cos theta ≤ platformRadius a :=
      by simpa only [mul_one] using! mul_le_mul_of_nonneg_left hcos hradius
    have hlower : a ≤ platformAngularDistance a theta := by
      unfold platformAngularDistance
      linarith [platformCenter_sub_radius a]
    exact ha.trans_le hlower
  unfold platformAngularDensity platformDensityCoefficient
  exact continuous_const.sub
    (continuous_const.div hdistance fun theta ↦ (hdistancePos theta).ne')
theorem intervalIntegrable_platformAngularDensity_mul_logDistance
    (k : ℝ) {a theta : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    IntervalIntegrable
      (fun phi : ℝ ↦
        platformAngularDensity k a phi *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi|)
      volume 0 Real.pi := by
  have hlog : IntervalIntegrable
      (fun phi : ℝ ↦
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi|)
      volume 0 Real.pi := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ platformAngularDistance a theta -
          platformAngularDistance a phi) Set.univ :=
      fun _ _ ↦ by
        unfold platformAngularDistance
        fun_prop
    have hmer : MeromorphicOn
        (fun phi : ℝ ↦ platformAngularDistance a theta -
          platformAngularDistance a phi)
        (Set.uIcc 0 Real.pi) :=
      fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  exact hlog.continuousOn_mul
    (continuous_platformAngularDensity_for_blockTangent
      k ha ha2.le).continuousOn
def platformResidualBlockMaterialVelocity
    (C : ResidualConfiguration ι)
    (a : ℝ) (i : ι) (theta : ℝ) : ℝ :=
  C.location i - platformAngularDistance a theta
theorem platformResidualMaterialField_eq_density_mul_blockVelocity
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) {theta : ℝ}
    (htheta : theta ∈ Ioc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualMaterialField C k a hk ha ha2 hthreshold theta =
      platformAngularDensity k a theta *
        platformResidualBlockMaterialVelocity C a i theta := by
  exact platformResidualMaterialField_eq_on_block C k a hk ha ha2
    hthreshold i htheta
def platformResidualBlockLogPotential
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) (theta : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ phi : ℝ in
      platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
      platformResidualBlockRight C k a hk ha ha2 hthreshold i,
      platformAngularDensity k a phi *
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi|
def platformResidualOffBlockDirectionalTerm
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : ι) (theta : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ phi : ℝ in
      platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
      platformResidualBlockRight C k a hk ha ha2 hthreshold j,
      platformAngularDensity k a phi *
        ((platformResidualBlockMaterialVelocity C a i theta -
            platformResidualBlockMaterialVelocity C a j phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi))
def platformResidualReducedDirectionalField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : ι) (theta : ℝ) : ℝ :=
  k * (platformResidualBlockMaterialVelocity C a i theta /
      platformAngularDistance a theta) +
    ∑ j ∈ Finset.univ.erase i,
      platformResidualOffBlockDirectionalTerm C k a hk ha ha2
        hthreshold i j theta -
    C.weight i
def platformResidualBlockLogTangentLower
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : ι) (theta : ℝ) : ℝ :=
  residualBackgroundAt C k i - platformPotentialConstant k a -
    C.weight i +
      platformResidualBlockLogPotential C k a hk ha ha2 hthreshold i theta
theorem measurable_platformResidualOffBlockDirectionalTerm
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i j : ι) :
    Measurable (platformResidualOffBlockDirectionalTerm C k a
      hk ha ha2 hthreshold i j) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold j
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold j).le
  have hjoint : Measurable (fun p : ℝ × ℝ ↦
      platformAngularDensity k a p.2 *
        ((platformResidualBlockMaterialVelocity C a i p.1 -
            platformResidualBlockMaterialVelocity C a j p.2) /
          (platformAngularDistance a p.1 -
            platformAngularDistance a p.2))) := by
    unfold platformResidualBlockMaterialVelocity platformAngularDensity
      platformDensityCoefficient platformAngularDistance
    fun_prop
  have hinner : StronglyMeasurable (fun theta : ℝ ↦
      ∫ phi : ℝ,
        platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi))
        ∂(volume.restrict (Ioc left right))) :=
    hjoint.stronglyMeasurable.integral_prod_right
  unfold platformResidualOffBlockDirectionalTerm
  change Measurable (fun theta : ℝ ↦ (1 / Real.pi) *
    ∫ phi : ℝ in left..right,
      platformAngularDensity k a phi *
        ((platformResidualBlockMaterialVelocity C a i theta -
            platformResidualBlockMaterialVelocity C a j phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi)))
  have hscaledEq : (fun theta : ℝ ↦ (1 / Real.pi) *
      ∫ phi : ℝ in left..right,
        platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi))) =
    fun theta : ℝ ↦ (1 / Real.pi) *
      ∫ phi : ℝ in Ioc left right,
        platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi)) := by
    funext theta
    rw [intervalIntegral.integral_of_le hleftRight]
  have hmeas : Measurable (fun theta : ℝ ↦ (1 / Real.pi) *
      ∫ phi : ℝ in Ioc left right,
        platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi))) :=
    measurable_const.mul hinner.measurable
  exact hscaledEq.symm ▸ hmeas
theorem measurable_platformResidualReducedDirectionalField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    Measurable (platformResidualReducedDirectionalField C k a
      hk ha ha2 hthreshold i) := by
  classical
  unfold platformResidualReducedDirectionalField
  have hdistance : Measurable (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hvelocity : Measurable
      (platformResidualBlockMaterialVelocity C a i) := by
    unfold platformResidualBlockMaterialVelocity
    exact measurable_const.sub hdistance
  apply Measurable.sub
  · apply Measurable.add
    · exact measurable_const.mul (hvelocity.div hdistance)
    · apply Finset.measurable_sum
      intro j _hj
      exact measurable_platformResidualOffBlockDirectionalTerm C k a
        hk ha ha2 hthreshold i j
  · exact measurable_const
def platformResidualPiecewiseReducedDirectionalField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (theta : ℝ) : ℝ :=
  ∑ i,
    (Ioc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
      (platformResidualReducedDirectionalField C k a
        hk ha ha2 hthreshold i) theta
theorem platformResidualPiecewiseReducedDirectionalField_eq_on_block
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) {theta : ℝ}
    (htheta : theta ∈ Ioc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualPiecewiseReducedDirectionalField C k a
        hk ha ha2 hthreshold theta =
      platformResidualReducedDirectionalField C k a
        hk ha ha2 hthreshold i theta := by
  classical
  unfold platformResidualPiecewiseReducedDirectionalField
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem htheta _
  · intro j _hj hji
    rcases lt_or_gt_of_ne hji with hji | hij
    · have hordered := platformResidualBlocks_ordered C k a hk ha ha2
        hthreshold hji
      have hrightLt :
          platformResidualBlockRight C k a hk ha ha2 hthreshold j < theta :=
        hordered.trans_lt htheta.1
      rw [indicator_of_notMem]
      exact fun hmem ↦ (not_le_of_gt hrightLt) hmem.2
    · have hordered := platformResidualBlocks_ordered C k a hk ha ha2
        hthreshold hij
      have hthetaLe : theta ≤
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j :=
        htheta.2.trans hordered
      rw [indicator_of_notMem]
      exact fun hmem ↦ (not_lt_of_ge hthetaLe) hmem.1
  · simp
theorem measurable_platformResidualPiecewiseReducedDirectionalField
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Measurable (platformResidualPiecewiseReducedDirectionalField C k a
      hk ha ha2 hthreshold) := by
  classical
  unfold platformResidualPiecewiseReducedDirectionalField
  apply Finset.measurable_sum
  intro i _hi
  exact (measurable_platformResidualReducedDirectionalField C k a
    hk ha ha2 hthreshold i).indicator measurableSet_Ioc
def platformResidualBlockLogTangentPairing
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) : ℝ :=
  (1 / Real.pi) *
    ∫ theta : ℝ in
      platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
      platformResidualBlockRight C k a hk ha ha2 hthreshold i,
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualBlockLogTangentLower C k a
          hk ha ha2 hthreshold i theta
def platformResidualReducedDirectionalBlockPairing
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) : ℝ :=
  (1 / Real.pi) *
    ∫ theta : ℝ in
      platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
      platformResidualBlockRight C k a hk ha ha2 hthreshold i,
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualReducedDirectionalField C k a
          hk ha ha2 hthreshold i theta
def platformResidualReducedDirectionalPairing
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) : ℝ :=
  (1 / Real.pi) *
    ∫ theta : ℝ in 0..Real.pi,
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualPiecewiseReducedDirectionalField C k a
          hk ha ha2 hthreshold theta
def PlatformResidualPairingIntegrable
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) : Prop :=
  (∀ i, IntervalIntegrable
    (fun theta : ℝ ↦
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualBlockLogTangentLower C k a
          hk ha ha2 hthreshold i theta)
    volume
    (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
    (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) ∧
  IntervalIntegrable
    (fun theta : ℝ ↦
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualPiecewiseReducedDirectionalField C k a
          hk ha ha2 hthreshold theta)
    volume 0 Real.pi
def platformResidualAngularTangentBlockTerm
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) : ℝ :=
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  platformAdjointIntervalMass
      a xMinus xPlus sigmaMinus sigmaPlus left right *
      (residualBackgroundAt C k i -
        platformPotentialConstant k a - C.weight i) +
    (1 / Real.pi ^ 2) *
      ∫ theta : ℝ in left..right,
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          ∫ phi : ℝ in left..right,
            platformAngularDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|
theorem platformResidualTangentBlockTerm_eq_angular
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (i : ι) :
    platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i =
      platformResidualAngularTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i := by
  rw [platformResidualTangentBlockTerm_eq_background]
  dsimp only [platformResidualAngularTangentBlockTerm]
  rw [platformDeficitBlockEnergy_eq_angularIntegral hk ha ha2 hthreshold
    hxMinus hxPlus hsigmaMinus hsigmaPlus
    (platformResidualBlockLeft_mem_Icc C k a hk ha ha2 hthreshold i).1
    (platformResidualBlockLeft_lt_right C k a hk ha ha2 hthreshold i)
    (platformResidualBlockRight_mem_Icc C k a hk ha ha2 hthreshold i).2]
theorem platformResidualAngularTangentBlockTerm_eq_logTangentPairing
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (i : ι)
    (hintegrable : IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualBlockLogTangentLower C k a
            hk ha ha2 hthreshold i theta)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualAngularTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i =
      platformResidualBlockLogTangentPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  let B : ℝ → ℝ := platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  let constant := residualBackgroundAt C k i -
    platformPotentialConstant k a - C.weight i
  let logPart : ℝ → ℝ :=
    platformResidualBlockLogPotential C k a hk ha ha2 hthreshold i
  have hleftMem :=
    platformResidualBlockLeft_mem_Icc C k a hk ha ha2 hthreshold i
  have hrightMem :=
    platformResidualBlockRight_mem_Icc C k a hk ha ha2 hthreshold i
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold i).le
  have hBfull : IntervalIntegrable B volume 0 Real.pi :=
    intervalIntegrable_platformAngularAdjointDensity
      hxMinus hxPlus ha2
  have hBblock : IntervalIntegrable B volume left right := by
    apply hBfull.mono_set
    rw [uIcc_of_le hleftRight, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleftMem.1 hrightMem.2
  have hconstant : IntervalIntegrable
      (fun theta : ℝ ↦ B theta * constant) volume left right :=
    hBblock.mul_const constant
  have hlogPart : IntervalIntegrable
      (fun theta : ℝ ↦ B theta * logPart theta) volume left right := by
    have hdiff := hintegrable.sub hconstant
    apply hdiff.congr
    intro theta _htheta
    dsimp only [B, logPart, constant]
    unfold platformResidualBlockLogTangentLower
    ring
  have hsplit :
      (∫ theta : ℝ in left..right,
          B theta *
            platformResidualBlockLogTangentLower C k a
              hk ha ha2 hthreshold i theta) =
        (∫ theta : ℝ in left..right, B theta * constant) +
          ∫ theta : ℝ in left..right, B theta * logPart theta := by
    rw [← intervalIntegral.integral_add hconstant hlogPart]
    apply intervalIntegral.integral_congr
    intro theta _htheta
    dsimp only [B, logPart, constant]
    unfold platformResidualBlockLogTangentLower
    ring
  have hconstantIntegral :
      (∫ theta : ℝ in left..right, B theta * constant) =
        (∫ theta : ℝ in left..right, B theta) * constant := by
    rw [intervalIntegral.integral_mul_const]
  have hlogScale :
      (∫ theta : ℝ in left..right, B theta * logPart theta) =
        (1 / Real.pi) *
          ∫ theta : ℝ in left..right,
            B theta *
              ∫ phi : ℝ in left..right,
                platformAngularDensity k a phi *
                  Real.log |platformAngularDistance a theta -
                    platformAngularDistance a phi| := by
    dsimp only [logPart, platformResidualBlockLogPotential]
    rw [show (fun theta : ℝ ↦
        B theta *
          ((1 / Real.pi) *
            ∫ phi : ℝ in left..right,
              platformAngularDensity k a phi *
                Real.log |platformAngularDistance a theta -
                  platformAngularDistance a phi|)) =
      fun theta : ℝ ↦ (1 / Real.pi) *
        (B theta *
          ∫ phi : ℝ in left..right,
            platformAngularDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|) by
          funext theta
          ring,
      intervalIntegral.integral_const_mul]
  dsimp only [platformResidualAngularTangentBlockTerm,
    platformResidualBlockLogTangentPairing]
  rw [hsplit, hconstantIntegral, hlogScale]
  unfold platformAdjointIntervalMass
  dsimp only [B, constant]
  ring
theorem platformResidualSupportingBound_iff_angular
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus M0 targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus) :
    PlatformResidualSupportingBound C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
        M0 targetWidth ↔
      M0 + ∑ i, platformResidualAngularTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        targetWidth := by
  unfold PlatformResidualSupportingBound
  simp_rw [platformResidualTangentBlockTerm_eq_angular C hk ha ha2
    hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus]
theorem platformResidualSupportingBound_of_angular
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus M0 targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hangular :
      M0 + ∑ i, platformResidualAngularTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        targetWidth) :
    PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth :=
  (platformResidualSupportingBound_iff_angular C hk ha ha2 hthreshold
    hxMinus hxPlus hsigmaMinus hsigmaPlus).2 hangular
omit [LinearOrder ι] in
theorem platformResidual_outside_log_tangent
    (C : ResidualConfiguration ι) {k a : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2) (i : ι)
    {theta : ℝ} (htheta : theta ∈ Icc 0 Real.pi) :
    k * (Real.log (C.location i) -
        Real.log (platformAngularDistance a theta)) ≤
      k * ((C.location i - platformAngularDistance a theta) /
        platformAngularDistance a theta) := by
  have hlocation : 0 < C.location i :=
    zero_lt_one.trans_le (C.location_mem i).1
  have hdistance : 0 < platformAngularDistance a theta :=
    ha.trans_le (platformAngularDistance_mem_Icc ha2.le htheta).1
  have hratio : 0 < C.location i / platformAngularDistance a theta :=
    div_pos hlocation hdistance
  have hlog := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div hlocation.ne' hdistance.ne'] at hlog
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hscaled := mul_le_mul_of_nonneg_left hlog hk0
  convert! hscaled using 1
  field_simp [hdistance.ne']
theorem log_abs_sub_le_difference_quotient
    {targetDifference referenceDifference : ℝ}
    (hsame : 0 < targetDifference * referenceDifference) :
    Real.log |targetDifference| - Real.log |referenceDifference| ≤
      (targetDifference - referenceDifference) / referenceDifference := by
  have htarget : targetDifference ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hsame
    exact (lt_irrefl 0) hsame
  have hreference : referenceDifference ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hsame
    exact (lt_irrefl 0) hsame
  have hratio : 0 < targetDifference / referenceDifference :=
    (div_pos_iff.mpr (mul_pos_iff.mp hsame))
  have hlog := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div htarget hreference] at hlog
  rw [Real.log_abs, Real.log_abs]
  convert! hlog using 1
  field_simp [hreference]
theorem platformResidual_offBlock_log_tangent
    (C : ResidualConfiguration ι) {k a : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hlocation : StrictMono C.location)
    {i j : ι} (hij : i ≠ j) {theta phi : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hphi : phi ∈ Icc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j)) :
    Real.log |C.location i - C.location j| -
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi| ≤
      ((C.location i - C.location j) -
          (platformAngularDistance a theta -
            platformAngularDistance a phi)) /
        (platformAngularDistance a theta -
          platformAngularDistance a phi) := by
  have hthetaIcc : theta ∈ Icc 0 Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans htheta.1.le,
      htheta.2.le.trans
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hphiIcc : phi ∈ Icc 0 Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold j).1.trans hphi.1,
      hphi.2.trans
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold j).2⟩
  apply log_abs_sub_le_difference_quotient
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hblocks := platformResidualBlocks_ordered C k a hk ha ha2
      hthreshold hij
    have hthetaPhi : theta < phi :=
      htheta.2.trans_le (hblocks.trans hphi.1)
    have hdistance := platformAngularDistance_strictMonoOn ha2
      hthetaIcc hphiIcc hthetaPhi
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hlocation hij))
      (sub_neg.mpr hdistance)
  · have hblocks := platformResidualBlocks_ordered C k a hk ha ha2
      hthreshold hji
    have hphiTheta : phi < theta :=
      (hphi.2.trans hblocks).trans_lt htheta.1
    have hdistance := platformAngularDistance_strictMonoOn ha2
      hphiIcc hthetaIcc hphiTheta
    exact mul_pos (sub_pos.mpr (hlocation hji))
      (sub_pos.mpr hdistance)
theorem platformResidual_offBlock_logPotential_tangent
    (C : ResidualConfiguration ι) {k a : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hlocation : StrictMono C.location)
    {i j : ι} (hij : i ≠ j) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    C.weight j * Real.log |C.location i - C.location j| -
        platformResidualBlockLogPotential C k a hk ha ha2
          hthreshold j theta ≤
      platformResidualOffBlockDirectionalTerm C k a hk ha ha2
        hthreshold i j theta := by
  classical
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold j
  let targetLog := Real.log |C.location i - C.location j|
  let referenceLog : ℝ → ℝ := fun phi ↦
    Real.log |platformAngularDistance a theta -
      platformAngularDistance a phi|
  let density : ℝ → ℝ := platformAngularDensity k a
  let quotient : ℝ → ℝ := fun phi ↦
    (platformResidualBlockMaterialVelocity C a i theta -
        platformResidualBlockMaterialVelocity C a j phi) /
      (platformAngularDistance a theta -
        platformAngularDistance a phi)
  have hleftMem :=
    platformResidualBlockLeft_mem_Icc C k a hk ha ha2 hthreshold j
  have hrightMem :=
    platformResidualBlockRight_mem_Icc C k a hk ha ha2 hthreshold j
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold j).le
  have hthetaIcc : theta ∈ Icc 0 Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans htheta.1.le,
      htheta.2.le.trans
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hlogFull :=
    intervalIntegrable_platformAngularDensity_mul_logDistance
      k ha ha2 (theta := theta)
  have hlogBlock : IntervalIntegrable
      (fun phi : ℝ ↦ density phi * referenceLog phi)
      volume left right := by
    apply hlogFull.mono_set
    rw [uIcc_of_le hleftRight, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleftMem.1 hrightMem.2
  have hdensityContinuous : Continuous density :=
    continuous_platformAngularDensity_for_blockTangent k ha ha2.le
  have hconstantBlock : IntervalIntegrable
      (fun phi : ℝ ↦ density phi * targetLog)
      volume left right :=
    (hdensityContinuous.mul continuous_const).intervalIntegrable left right
  have hlowerIntegrable : IntervalIntegrable
      (fun phi : ℝ ↦ density phi *
        (targetLog - referenceLog phi)) volume left right := by
    simpa only [mul_sub] using! hconstantBlock.sub hlogBlock
  have hdenominator (phi : ℝ) (hphi : phi ∈ Icc left right) :
      platformAngularDistance a theta -
          platformAngularDistance a phi ≠ 0 := by
    have hphiIcc : phi ∈ Icc 0 Real.pi :=
      ⟨hleftMem.1.trans hphi.1, hphi.2.trans hrightMem.2⟩
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hblocks := platformResidualBlocks_ordered C k a hk ha ha2
        hthreshold hij
      have hthetaPhi : theta < phi :=
        htheta.2.trans_le (hblocks.trans hphi.1)
      exact (sub_neg.mpr (platformAngularDistance_strictMonoOn ha2
        hthetaIcc hphiIcc hthetaPhi)).ne
    · have hblocks := platformResidualBlocks_ordered C k a hk ha ha2
        hthreshold hji
      have hphiTheta : phi < theta :=
        (hphi.2.trans hblocks).trans_lt htheta.1
      exact (sub_pos.mpr (platformAngularDistance_strictMonoOn ha2
        hphiIcc hthetaIcc hphiTheta)).ne'
  have hdistanceContinuous : Continuous (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hquotientContinuous : ContinuousOn quotient (Icc left right) := by
    have hn : Continuous (fun phi : ℝ ↦
        platformResidualBlockMaterialVelocity C a i theta -
          (C.location j - platformAngularDistance a phi)) :=
      continuous_const.sub (continuous_const.sub hdistanceContinuous)
    have hd : Continuous (fun phi : ℝ ↦ platformAngularDistance a theta -
        platformAngularDistance a phi) := continuous_const.sub hdistanceContinuous
    exact hn.continuousOn.div hd.continuousOn hdenominator
  have hupperIntegrable : IntervalIntegrable
      (fun phi : ℝ ↦ density phi * quotient phi)
      volume left right := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hleftRight]
    exact hdensityContinuous.continuousOn.mul hquotientContinuous
  have hintegral :
      (∫ phi : ℝ in left..right,
          density phi * (targetLog - referenceLog phi)) ≤
        ∫ phi : ℝ in left..right, density phi * quotient phi := by
    apply intervalIntegral.integral_mono_on hleftRight
      hlowerIntegrable hupperIntegrable
    intro phi hphi
    have hphiIcc : phi ∈ Icc 0 Real.pi :=
      ⟨hleftMem.1.trans hphi.1, hphi.2.trans hrightMem.2⟩
    have hdensityNonneg : 0 ≤ density phi :=
      platformAngularDensity_nonneg (zero_le_one.trans hk) ha ha2.le
        hthreshold hphiIcc
    apply mul_le_mul_of_nonneg_left _ hdensityNonneg
    have htangent := platformResidual_offBlock_log_tangent C hk ha ha2
      hthreshold hlocation hij htheta hphi
    dsimp only [targetLog, referenceLog, quotient,
      platformResidualBlockMaterialVelocity]
    convert! htangent using 1
    ring_nf
  have hscaled := mul_le_mul_of_nonneg_left hintegral
    (one_div_nonneg.mpr Real.pi_pos.le)
  have hintegralSplit :
      (∫ phi : ℝ in left..right,
          density phi * (targetLog - referenceLog phi)) =
        (∫ phi : ℝ in left..right, density phi) * targetLog -
          ∫ phi : ℝ in left..right,
            density phi * referenceLog phi := by
    calc
      (∫ phi : ℝ in left..right,
          density phi * (targetLog - referenceLog phi)) =
        ∫ phi : ℝ in left..right,
          ((fun x : ℝ ↦ density x * targetLog) -
            fun x : ℝ ↦ density x * referenceLog x) phi := by
          apply intervalIntegral.integral_congr
          intro phi _hphi
          simp only [Pi.sub_apply]
          ring
      _ = (∫ phi : ℝ in left..right, density phi * targetLog) -
          ∫ phi : ℝ in left..right,
            density phi * referenceLog phi :=
        intervalIntegral.integral_sub hconstantBlock hlogBlock
      _ = (∫ phi : ℝ in left..right, density phi) * targetLog -
          ∫ phi : ℝ in left..right,
            density phi * referenceLog phi := by
        rw [intervalIntegral.integral_mul_const]
  rw [hintegralSplit] at hscaled
  have hmass := platformReferenceIntervalMass_residualBlock
    C k a hk ha ha2 hthreshold j
  change C.weight j * targetLog -
      (1 / Real.pi) *
        (∫ phi : ℝ in left..right, density phi * referenceLog phi) ≤
    (1 / Real.pi) *
      ∫ phi : ℝ in left..right, density phi * quotient phi
  change (1 / Real.pi) * (∫ phi : ℝ in left..right, density phi) =
    C.weight j at hmass
  calc
    C.weight j * targetLog -
        (1 / Real.pi) *
          (∫ phi : ℝ in left..right, density phi * referenceLog phi) =
      (1 / Real.pi) *
        ((∫ phi : ℝ in left..right, density phi) * targetLog -
          ∫ phi : ℝ in left..right,
            density phi * referenceLog phi) := by
      rw [← hmass]
      ring
    _ ≤ (1 / Real.pi) *
        ∫ phi : ℝ in left..right, density phi * quotient phi := hscaled
theorem platformResidualBlockLogTangentLower_le_reducedDirectionalField
    (C : ResidualConfiguration ι) {k a : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hlocation : StrictMono C.location)
    (i : ι) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualBlockLogTangentLower C k a hk ha ha2
        hthreshold i theta ≤
      platformResidualReducedDirectionalField C k a hk ha ha2
        hthreshold i theta := by
  classical
  have hthetaIcc : theta ∈ Icc 0 Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans htheta.1.le,
      htheta.2.le.trans
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hBoundaryOut0 := platformResidual_outside_log_tangent C hk ha ha2 i
    hthetaIcc
  have hoffSum :
      (∑ j ∈ Finset.univ.erase i,
          (C.weight j * Real.log |C.location i - C.location j| -
            platformResidualBlockLogPotential C k a hk ha ha2
              hthreshold j theta)) ≤
        ∑ j ∈ Finset.univ.erase i,
          platformResidualOffBlockDirectionalTerm C k a hk ha ha2
            hthreshold i j theta := by
    apply Finset.sum_le_sum
    intro j hj
    exact platformResidual_offBlock_logPotential_tangent C hk ha ha2
      hthreshold hlocation (Finset.ne_of_mem_erase hj).symm htheta
  have hlogIntegrable :=
    intervalIntegrable_platformAngularDensity_mul_logDistance
      k ha ha2 (theta := theta)
  have hpartition := sum_intervalIntegral_platformResidualBlocks
    C k a hk ha ha2 hthreshold hlogIntegrable
  have hpotential := integral_platformAngularDensity_log_potential
    (k := k) (a := a) (theta := theta) ha ha2 hthetaIcc
  have hcommute :
      (∫ phi : ℝ in 0..Real.pi,
          platformAngularDensity k a phi *
            Real.log |platformAngularDistance a theta -
              platformAngularDistance a phi|) =
        ∫ phi : ℝ in 0..Real.pi,
          Real.log |platformAngularDistance a theta -
              platformAngularDistance a phi| *
            platformAngularDensity k a phi := by
    apply intervalIntegral.integral_congr
    intro phi _hphi
    ring
  have hpotentialBlocks :
      k * Real.log (platformAngularDistance a theta) +
          ∑ j, platformResidualBlockLogPotential C k a hk ha ha2
            hthreshold j theta =
        platformPotentialConstant k a := by
    unfold platformResidualBlockLogPotential
    rw [← Finset.mul_sum, hpartition, hcommute]
    simpa only [platformPotentialConstant] using! hpotential
  have hblockSplit :
      (∑ j, platformResidualBlockLogPotential C k a hk ha ha2
          hthreshold j theta) =
        (∑ j ∈ Finset.univ.erase i,
          platformResidualBlockLogPotential C k a hk ha ha2
            hthreshold j theta) +
          platformResidualBlockLogPotential C k a hk ha ha2
            hthreshold i theta := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hlowerEq :
      platformResidualBlockLogTangentLower C k a hk ha ha2
          hthreshold i theta =
        k * (Real.log (C.location i) -
            Real.log (platformAngularDistance a theta)) +
          (∑ j ∈ Finset.univ.erase i,
            (C.weight j * Real.log |C.location i - C.location j| -
              platformResidualBlockLogPotential C k a hk ha ha2
                hthreshold j theta)) -
          C.weight i := by
    unfold platformResidualBlockLogTangentLower residualBackgroundAt
    rw [← hpotentialBlocks, hblockSplit, Finset.sum_sub_distrib]
    ring_nf
    simp
    abel
  rw [hlowerEq]
  unfold platformResidualReducedDirectionalField
  have htotal := add_le_add hBoundaryOut0 hoffSum
  simpa only [platformResidualBlockMaterialVelocity] using!
    sub_le_sub_right htotal (C.weight i)
theorem sum_platformResidualReducedDirectionalBlockPairing_eq_pairing
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hintegrable : IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualPiecewiseReducedDirectionalField C k a
            hk ha ha2 hthreshold theta)
      volume 0 Real.pi) :
    (∑ i, platformResidualReducedDirectionalBlockPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) =
      platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  let G : ℝ → ℝ := fun theta ↦
    platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta *
      platformResidualPiecewiseReducedDirectionalField C k a
        hk ha ha2 hthreshold theta
  have hblock (i : ι) :
      (∫ theta : ℝ in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
          platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformResidualReducedDirectionalField C k a
              hk ha ha2 hthreshold i theta) =
        ∫ theta : ℝ in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
          platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          G theta := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with theta
    intro htheta
    rw [uIoc_of_le (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold i).le] at htheta
    dsimp only [G]
    rw [platformResidualPiecewiseReducedDirectionalField_eq_on_block
      C k a hk ha ha2 hthreshold i htheta]
  have hpartition := sum_intervalIntegral_platformResidualBlocks
    C k a hk ha ha2 hthreshold hintegrable
  unfold platformResidualReducedDirectionalBlockPairing
    platformResidualReducedDirectionalPairing
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ i, ∫ theta : ℝ in
        platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
        platformResidualBlockRight C k a hk ha ha2 hthreshold i,
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualReducedDirectionalField C k a
            hk ha ha2 hthreshold i theta) =
      ∑ i, ∫ theta : ℝ in
        platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
        platformResidualBlockRight C k a hk ha ha2 hthreshold i,
        G theta := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact hblock i
    _ = ∫ theta : ℝ in 0..Real.pi, G theta := hpartition
theorem platformResidualBlockLogTangentPairing_le_reducedDirectionalBlockPairing
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hlocation : StrictMono C.location) (i : ι)
    (hlowerIntegrable : IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualBlockLogTangentLower C k a
            hk ha ha2 hthreshold i theta)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hupperIntegrable : IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualReducedDirectionalField C k a
            hk ha ha2 hthreshold i theta)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualBlockLogTangentPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
      platformResidualReducedDirectionalBlockPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i := by
  have hintegral :
      (∫ theta : ℝ in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
          platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformResidualBlockLogTangentLower C k a
              hk ha ha2 hthreshold i theta) ≤
        ∫ theta : ℝ in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
          platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformResidualReducedDirectionalField C k a
              hk ha ha2 hthreshold i theta := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo
      (platformResidualBlockLeft_lt_right C k a hk ha ha2
        hthreshold i).le hlowerIntegrable hupperIntegrable
    intro theta htheta
    have hthetaIcc : theta ∈ Icc 0 Real.pi :=
      ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
          hthreshold i).1.trans htheta.1.le,
        htheta.2.le.trans
          (platformResidualBlockRight_mem_Icc C k a hk ha ha2
            hthreshold i).2⟩
    apply mul_le_mul_of_nonneg_left
      (platformResidualBlockLogTangentLower_le_reducedDirectionalField
        C hk ha ha2 hthreshold hlocation i htheta)
    exact platformAngularAdjointDensity_nonneg hxMinus hxPlus
      hsigmaMinus hsigmaPlus ha2 hthetaIcc
  unfold platformResidualBlockLogTangentPairing
    platformResidualReducedDirectionalBlockPairing
  exact mul_le_mul_of_nonneg_left hintegral
    (one_div_nonneg.mpr Real.pi_pos.le)
theorem sum_platformResidualAngularTangentBlockTerm_le_reducedFieldPairing
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hlocation : StrictMono C.location)
    (hintegrable : PlatformResidualPairingIntegrable C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    (∑ i, platformResidualAngularTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
      platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  have hupper (i : ι) : IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualReducedDirectionalField C k a
            hk ha ha2 hthreshold i theta)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i) := by
    have hrestricted := hintegrable.2.mono_set (by
      rw [uIcc_of_le (platformResidualBlockLeft_lt_right C k a hk ha ha2
          hthreshold i).le, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc
        (platformResidualBlockLeft_mem_Icc C k a hk ha ha2
          hthreshold i).1
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2)
    apply hrestricted.congr
    intro theta htheta
    rw [uIoc_of_le (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold i).le] at htheta
    change platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualPiecewiseReducedDirectionalField C k a
          hk ha ha2 hthreshold theta =
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualReducedDirectionalField C k a
          hk ha ha2 hthreshold i theta
    rw [platformResidualPiecewiseReducedDirectionalField_eq_on_block
      C k a hk ha ha2 hthreshold i htheta]
  have hblockSum :
      (∑ i, platformResidualBlockLogTangentPairing C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
        ∑ i, platformResidualReducedDirectionalBlockPairing C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i := by
    apply Finset.sum_le_sum
    intro i _hi
    exact platformResidualBlockLogTangentPairing_le_reducedDirectionalBlockPairing
      C hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hlocation i (hintegrable.1 i) (hupper i)
  have hleft :
      (∑ i, platformResidualAngularTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) =
        ∑ i, platformResidualBlockLogTangentPairing C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i := by
    apply Finset.sum_congr rfl
    intro i _hi
    exact platformResidualAngularTangentBlockTerm_eq_logTangentPairing
      C hk ha ha2 hthreshold hxMinus hxPlus i (hintegrable.1 i)
  rw [hleft]
  calc
    (∑ i, platformResidualBlockLogTangentPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
      ∑ i, platformResidualReducedDirectionalBlockPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i := hblockSum
    _ = platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold :=
      sum_platformResidualReducedDirectionalBlockPairing_eq_pairing
        C hk ha ha2 hthreshold hintegrable.2
theorem sum_platformResidualTangentBlockTerm_le_reducedFieldPairing
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hlocation : StrictMono C.location)
    (hintegrable : PlatformResidualPairingIntegrable C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    (∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
      platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  simp_rw [platformResidualTangentBlockTerm_eq_angular C hk ha ha2
    hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus]
  exact sum_platformResidualAngularTangentBlockTerm_le_reducedFieldPairing
    C hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hlocation hintegrable
theorem platformResidualSupportingBound_of_reducedFieldPairing
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus M0 targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hlocation : StrictMono C.location)
    (hintegrable : PlatformResidualPairingIntegrable C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold)
    (hpairing : M0 + platformResidualReducedDirectionalPairing C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold ≤
      targetWidth) :
    PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth := by
  unfold PlatformResidualSupportingBound
  have hsum := sum_platformResidualTangentBlockTerm_le_reducedFieldPairing
    C hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hlocation hintegrable
  calc
    M0 + ∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
      M0 + platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
      exact add_le_add_right hsum M0
    _ ≤ targetWidth := hpairing
end
end Erdos1038
end
section
open Set Polynomial
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualBlockLogTangentLower_le_directionalField
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (i : NormalizedResidualIndex h) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold i)
      (platformResidualBlockRight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold i)) :
    platformResidualBlockLogTangentLower
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold i theta ≤
      platformResidualReducedDirectionalField
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold i theta := by
  exact platformResidualBlockLogTangentLower_le_reducedDirectionalField
    (h.normalizedResidualConfiguration hres) hk ha ha2 hthreshold
      (h.normalizedResidualConfiguration_location_strictMono hres)
      i htheta
theorem normalized_sum_platformResidualTangentBlockTerm_le_reducedFieldPairing
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxMinus : xMinus < platformA) (hxPlus : xPlus < platformA)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hintegrable : PlatformResidualPairingIntegrable
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    (∑ i, platformResidualTangentBlockTerm
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
      platformResidualReducedDirectionalPairing
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  exact sum_platformResidualTangentBlockTerm_le_reducedFieldPairing
    (h.normalizedResidualConfiguration hres) hk ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus
      (h.normalizedResidualConfiguration_location_strictMono hres)
      hintegrable
theorem normalized_platformResidualSupportingBound_of_reducedFieldPairing
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 targetWidth : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxMinus : xMinus < platformA) (hxPlus : xPlus < platformA)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hintegrable : PlatformResidualPairingIntegrable
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold)
    (hpairing : M0 + platformResidualReducedDirectionalPairing
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold ≤
      targetWidth) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth := by
  exact platformResidualSupportingBound_of_reducedFieldPairing
    (h.normalizedResidualConfiguration hres) hk ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus
      (h.normalizedResidualConfiguration_location_strictMono hres)
      hintegrable hpairing
end EndpointNormalizationHypotheses
end
end Erdos1038
end
