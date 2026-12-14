import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.TestFunctions

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def qLaw (c a : ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (qDensity c a x))

def absLaw (c a : ℝ) : Measure ℝ := Measure.dirac 0 + qLaw c a

def polarity (x : ℝ) : ℝ := if x = 0 then 1 else -1

def signedEval (q h : ℝ → ℝ) := h 0 - ∫ x, q x*h x

def signedDouble (q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) :=
  signedEval q (fun b ↦ signedEval q (H b))

theorem qDensity_measurable (c a : ℝ) : Measurable (qDensity c a) := (hardDensity_measurable c (-a)).neg

theorem qLaw_univ {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    qLaw c a univ = 1 := by
  rw [qLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (qDensity_mass hc ha hb).1
      (ae_of_all _ (qDensity_nonneg hc ha hb)),(qDensity_mass hc ha hb).2,ENNReal.ofReal_one]

theorem absLaw_univ {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    absLaw c a univ = 2 := by
  simp [absLaw,qLaw_univ hc ha hb]
  norm_num

theorem qLaw_finite {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    IsFiniteMeasure (qLaw c a) := ⟨by rw [qLaw_univ hc ha hb]; exact ENNReal.one_lt_top⟩

theorem absLaw_finite {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    IsFiniteMeasure (absLaw c a) := ⟨by rw [absLaw_univ hc ha hb]; finiteness⟩

theorem qLaw_apply {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) {s : Set ℝ} (hs : MeasurableSet s) :
    qLaw c a s = ENNReal.ofReal (∫ x in s, qDensity c a x) := by
  rw [qLaw,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal
    (qDensity_mass hc ha hb).1.integrableOn (ae_of_all _ (qDensity_nonneg hc ha hb))]

theorem qLaw_integral {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (h : ℝ → ℝ) :
    (∫ x, h x ∂qLaw c a) = ∫ x, qDensity c a x * h x := by
  change (∫ x, h x ∂volume.withDensity (ENNReal.ofReal ∘ qDensity c a)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp (qDensity_measurable _ _)).aemeasurable
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp_rw [Function.comp_apply,ENNReal.toReal_ofReal (qDensity_nonneg hc ha hb _),smul_eq_mul]

theorem absLaw_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    ∀ᵐ x ∂absLaw c a, 0 ≤ x := by
  rw [absLaw,ae_add_measure_iff]
  constructor
  · simp
  · rw [ae_iff]
    simp only [not_le]
    change qLaw c a (Iio 0) = 0
    rw [qLaw_apply hc ha hb measurableSet_Iio]
    have hz (x : ℝ) (hx : x ∈ Iio 0) : qDensity c a x = 0 := by
      simp [qDensity, hardDensity,not_le_of_gt (hx.trans hc)]
    rw [setIntegral_congr_fun (g := fun _ ↦ (0:ℝ)) measurableSet_Iio hz]
    simp

theorem absLaw_tail {c a r : ℝ} (hr : 0 ≤ r) :
    absLaw c a (Ioi r) = qLaw c a (Ioi r) := by
  rw [absLaw,add_apply]
  simp [Measure.dirac_apply', Set.indicator_of_notMem (show (0:ℝ) ∉ Ioi r from not_lt.mpr hr)]

theorem polarity_bound : boundedField polarity := by
  refine ⟨Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const measurable_const,1,fun x ↦ ?_⟩
  by_cases hh : x = 0 <;> simp [polarity,hh]

theorem polarity_abs (x : ℝ) : |polarity x| = 1 := by by_cases h : x=0 <;> simp [polarity,h]

theorem polarity_eval {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) {f : ℝ → ℝ}
    (hf : boundedField f) :
    (∫ x, polarity x*f x ∂absLaw c a) = signedEval (qDensity c a) f := by
  let := qLaw_finite hc ha hb
  have hB : boundedField (fun x ↦ polarity x*f x) := by
    obtain ⟨hm,B,hB⟩ := hf
    exact ⟨polarity_bound.1.mul hm,B,fun x ↦ by rw [abs_mul,polarity_abs,one_mul]; exact hB x⟩
  rw [absLaw,integral_add_measure (hB.integrable _) (hB.integrable _),integral_dirac,
    qLaw_integral hc ha hb]
  have he (x : ℝ) : qDensity c a x*(polarity x*f x) = -(qDensity c a x*f x) := by
    by_cases h : x=0
    · subst x
      simp [qDensity,hardDensity,not_le_of_gt hc]
    · simp [polarity,h]
  have heq : (fun x ↦ qDensity c a x*(polarity x*f x)) = fun x ↦ -(qDensity c a x*f x) := funext he
  rw [heq,integral_neg]
  simp [signedEval,polarity,sub_eq_add_neg]

theorem eval_prod_polarity {H : ℝ → ℝ → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1)
    (hm : Measurable (fun p : ℝ × ℝ ↦ H p.1 p.2))
    (hB : ∃ B : ℝ, ∀ b d, |H b d| ≤ B) :
    (∫ p : ℝ × ℝ, polarity p.1*polarity p.2*H p.1 p.2 ∂(absLaw c a).prod (absLaw c a)) =
      signedDouble (qDensity c a) H := by
  let μ := absLaw c a
  let : IsFiniteMeasure μ := absLaw_finite hc ha hb
  obtain ⟨C,hC⟩ := hB
  have hG : Measurable (fun p : ℝ × ℝ ↦ polarity p.2*H p.1 p.2) :=
    (polarity_bound.1.comp measurable_snd).mul hm
  have hhm : Measurable (fun p : ℝ × ℝ ↦ (polarity p.1*polarity p.2)*H p.1 p.2) :=
    ((polarity_bound.1.comp measurable_fst).mul (polarity_bound.1.comp measurable_snd)).mul hm
  have hi : Integrable (fun p : ℝ × ℝ ↦ polarity p.1*polarity p.2*H p.1 p.2) (μ.prod μ) := by
    apply (integrable_const C).mono' hhm.aestronglyMeasurable
    exact ae_of_all _ (fun p ↦ by simp only [Real.norm_eq_abs,abs_mul,polarity_abs,one_mul]; exact hC _ _)
  have hs (b : ℝ) : boundedField (H b) :=
    ⟨hm.comp (measurable_const.prodMk measurable_id),C,hC b⟩
  let I := fun b ↦ ∫ d, polarity d*H b d ∂μ
  have hI : boundedField I := by
    refine ⟨hG.stronglyMeasurable.integral_prod_right'.measurable, μ.real univ*C, fun b ↦ ?_⟩
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ _ : ℝ, C ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ abs_nonneg _)) (integrable_const _)
        exact ae_of_all _ (fun d ↦ by change |polarity d * H b d| ≤ C; rw [abs_mul,polarity_abs,one_mul]; exact hC b d)
      _ = _ := by simp [smul_eq_mul]
  have he (b : ℝ) : I b = signedEval (qDensity c a) (H b) := polarity_eval hc ha hb (hs b)
  rw [integral_prod _ hi, signedDouble, ← funext he, ← polarity_eval hc ha hb hI]
  apply integral_congr_ae
  filter_upwards with b
  simp only [I,mul_assoc,integral_const_mul]

end AquilaSpline
