import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SignedKernel
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralOperator

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

theorem plainPair_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ ↦ plainPair f p.1 p.2) := by
  let h : Measurable (fun v : (ℝ × ℝ) × ℝ ↦ f (v.2+v.1.1)*f (v.2+v.1.2)) :=
    (hf.comp (measurable_snd.add (measurable_fst.comp measurable_fst))).mul
      (hf.comp (measurable_snd.add (measurable_snd.comp measurable_fst)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem plainPair_bound {f : ℝ → ℝ} (hf : MemLp f 2) (b d : ℝ) :
    |plainPair f b d| ≤ fullSq f := abs_integral_le_integral_abs.trans (abs_corr_bound hf b d)

theorem signed_diagonal {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1)
    {f : ℝ → ℝ} (hB : boundedField f) (hf : MemLp f 2) :
    signedDouble (qDensity c a) (plainPair f) =
      fullSq (fun x ↦ signedEval (qDensity c a) (fun b ↦ f (x+b))) := by
  let μ := absLaw c a
  let : IsFiniteMeasure μ := absLaw_finite hc ha hb
  let φ := fun (p : ℝ × ℝ) (x : ℝ) ↦ (polarity p.1*polarity p.2)*(f (x+p.1)*f (x+p.2))
  have hφ : Measurable (Function.uncurry φ) := by
    exact ((polarity_bound.1.comp (measurable_fst.comp measurable_fst)).mul
      (polarity_bound.1.comp (measurable_snd.comp measurable_fst))).mul
      ((hB.1.comp (measurable_snd.add (measurable_fst.comp measurable_fst))).mul
        (hB.1.comp (measurable_snd.add (measurable_snd.comp measurable_fst))))
  have hint : Integrable (Function.uncurry φ) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hφ.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with p
      change Integrable (fun x ↦ (polarity p.1*polarity p.2)*(f (x+p.1)*f (x+p.2))) volume
      exact (integrable_pair_translate hf p.1 p.2).const_mul (polarity p.1*polarity p.2)
    · have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ x : ℝ, ‖φ p x‖) (μ.prod μ) :=
        hφ.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      apply (integrable_const (fullSq f)).mono' hm
      filter_upwards with p
      simp only [φ,Real.norm_eq_abs,abs_mul,polarity_abs,one_mul]
      rw [abs_of_nonneg (integral_nonneg (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
      simpa only [abs_mul] using abs_corr_bound hf p.1 p.2
  have hpair (p : ℝ × ℝ) : (∫ x, φ p x) = polarity p.1*polarity p.2*plainPair f p.1 p.2 :=
    integral_const_mul _ _
  have htest (x : ℝ) : boundedField (fun b ↦ f (x+b)) := by
    obtain ⟨hm,C,hC⟩ := hB
    exact ⟨hm.comp (measurable_const.add measurable_id), C, fun _ ↦ hC _⟩
  have hsep (x : ℝ) : (∫ p, φ p x ∂μ.prod μ) =
      (signedEval (qDensity c a) (fun b ↦ f (x+b)))^2 := by
    let j := fun b ↦ polarity b * f (x+b)
    have he (p : ℝ × ℝ) : φ p x = j p.1 * j p.2 := by dsimp only [φ,j]; ring
    simp_rw [he]
    rw [integral_prod_mul]
    change (∫ b, polarity b*f (x+b) ∂absLaw c a)*(∫ b, polarity b*f (x+b) ∂absLaw c a) = _
    rw [polarity_eval hc ha hb (htest x),sq]
  rw [← eval_prod_polarity hc ha hb (plainPair_measurable hB.1) ⟨_,plainPair_bound hf⟩]
  change (∫ p, polarity p.1*polarity p.2*plainPair f p.1 p.2 ∂μ.prod μ) = _
  simp_rw [← hpair]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ hsep)

theorem qDensity_scale {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    c * qDensity c a (c*b) = qDensity 1 a b := by
  by_cases hb : 1 ≤ b
  · have he : c ≤ c*b := by simpa using mul_le_mul_of_nonneg_left hb hc.le
    rw [qDensity_eq he,qDensity_eq hb]
    field_simp
  · have he : ¬c ≤ c*b := by simpa [hc] using hb
    simp [qDensity,hardDensity,he,hb]

theorem signedEval_spectral {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (x : ℝ) :
    signedEval (qDensity c (3/4)) (fun b ↦ f (x+b)) = spectralValue c f x := by
  unfold signedEval spectralValue
  simp only [add_zero]
  congr 1
  let h := fun t ↦ qDensity c (3/4) t * f (x+t)
  have hv := Measure.integral_comp_mul_left h c
  change (∫ t, h (c*t)) = |c⁻¹| • ∫ t, h t at hv
  rw [abs_of_pos (inv_pos.mpr hc),smul_eq_mul] at hv
  change (∫ t, h t) = _
  calc
    _ = c*(∫ t, h (c*t)) := by rw [hv,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
    _ = ∫ t, c*(qDensity c (3/4) (c*t)*f (x+c*t)) := (integral_const_mul _ _).symm
    _ = _ := by simp_rw [← mul_assoc,qDensity_scale hc]; rfl

end AquilaSpline
