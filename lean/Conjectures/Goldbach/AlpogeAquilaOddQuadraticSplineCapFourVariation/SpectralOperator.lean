import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ShiftGram
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NormChord
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelBounds

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def translateL (t : ℝ) : RealL2 →L[ℝ] RealL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ t+x)
    (measurePreserving_add_left volume t)).toContinuousLinearMap

theorem translateL_norm (t : ℝ) (u : RealL2) : ‖translateL t u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving _ _

theorem translateL_cont (u : RealL2) : Continuous (fun t ↦ translateL t u) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  change Continuous (fun t : ℝ ↦ DomAddAct.mk t +ᵥ u)
  exact DomAddAct.continuous_mk.vadd continuous_const

theorem translateL_ae {f : ℝ → ℝ} (hf : MemLp f 2) (t : ℝ) :
    (translateL t (hf.toLp f) : ℝ → ℝ) =ᵐ[volume] fun x ↦ f (x+t) := by
  have hm := measurePreserving_add_left volume t
  change ((Lp.compMeasurePreserving (fun x : ℝ ↦ t+x) hm (hf.toLp f) : RealL2) : ℝ → ℝ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hm,
    hm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with x hx hy
  simpa [Function.comp_def,add_comm] using hx.trans hy

theorem translateL_add (a b : ℝ) (u : RealL2) : translateL (a+b) u =
    translateL a (translateL b u) := by
  let ha := measurePreserving_add_left volume a
  let hb := measurePreserving_add_left volume b
  change Lp.compMeasurePreserving (fun x : ℝ ↦ a+b+x) _ u =
    Lp.compMeasurePreserving (fun x : ℝ ↦ a+x) ha
      (Lp.compMeasurePreserving (fun x : ℝ ↦ b+x) hb u)
  rw [← Lp.compMeasurePreserving_comp_apply u hb ha]
  congr 2
  funext x
  change a+b+x = b+(a+x)
  ring

theorem translateL_zero (u : RealL2) : translateL 0 u = u := by
  change (0 : ℝᵈᵃᵃ) +ᵥ u = u
  exact zero_vadd _ _

theorem translation_average_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hfb : boundedField f) (hf : MemLp f 2) {z : α → ℝ} (hz : Measurable z) :
    ((∫ v, translateL (z v) (hf.toLp f) ∂μ : RealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∫ v, f (x+z v) ∂μ := by
  obtain ⟨hm,C,hC⟩ := hfb
  have hti : Integrable (fun v ↦ translateL (z v) (hf.toLp f)) μ :=
    (integrable_const ‖hf.toLp f‖).mono'
      (((translateL_cont _).stronglyMeasurable.comp_measurable hz).aestronglyMeasurable)
      (ae_of_all _ (fun v ↦ (translateL_norm _ _).le))
  have hp (s : Set ℝ) (hμs : volume s < ∞) :
      Integrable (fun p : α × ℝ ↦ f (p.2+z p.1)) (μ.prod (volume.restrict s)) := by
    letI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
    exact (integrable_const C).mono'
      ((hm.comp (measurable_snd.add (hz.comp measurable_fst))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hC (p.2+z p.1))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne
  · exact fun s _ hs ↦ (hp s hs).integral_prod_right
  · intro s hs hμs
    rw [← L2.inner_indicatorConstLp_one hs hμs.ne, ← integral_inner hti]
    calc
      _ = ∫ v, ∫ x in s, (translateL (z v) (hf.toLp f)) x ∂volume ∂μ := by
        simp_rw [L2.inner_indicatorConstLp_one hs hμs.ne]
      _ = ∫ v, ∫ x in s, f (x+z v) ∂volume ∂μ := by
        apply integral_congr_ae
        filter_upwards with v
        exact integral_congr_ae (ae_restrict_of_ae (translateL_ae hf _))
      _ = _ := integral_integral_swap (hp s hμs)

theorem translation_FTC_le {f p : ℝ → ℝ} (hf : MemLp f 2) (hp : MemLp p 2) (hb : boundedField p)
    (he : ∀ x y, f y-f x = ∫ t in x..y, p t) {a b : ℝ} (hab : a ≤ b) :
    translateL b (hf.toLp f)-translateL a (hf.toLp f) =
      ∫ t in a..b, translateL t (hp.toLp p) := by
  rw [intervalIntegral.integral_of_le hab]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (translateL b (hf.toLp f)) (translateL a (hf.toLp f)),
    translateL_ae hf b,translateL_ae hf a,
    translation_average_ae (μ := volume.restrict (Ioc a b)) hb hp measurable_id] with x h₀ h₁ h₂ h₃
  simp only [id_eq] at h₃
  rw [h₀, Pi.sub_apply,h₁,h₂,h₃,← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_comp_add_left]
  exact he _ _

theorem translation_FTC {f p : ℝ → ℝ} (hf : MemLp f 2) (hp : MemLp p 2) (hb : boundedField p)
    (he : ∀ x y, f y-f x = ∫ t in x..y, p t) (a b : ℝ) :
    translateL b (hf.toLp f)-translateL a (hf.toLp f) =
      ∫ t in a..b, translateL t (hp.toLp p) := by
  rcases le_total a b with h | h
  · exact translation_FTC_le hf hp hb he h
  · rw [intervalIntegral.integral_symm b a,← translation_FTC_le hf hp hb he h,neg_sub]

theorem translation_deriv {f p : ℝ → ℝ} (hf : MemLp f 2) (hp : MemLp p 2) (hb : boundedField p)
    (he : ∀ x y, f y-f x = ∫ t in x..y, p t) (x : ℝ) :
    HasDerivAt (fun t ↦ translateL t (hf.toLp f)) (translateL x (hp.toLp p)) x := by
  have hfun : (fun t ↦ translateL t (hf.toLp f)) =
      fun t ↦ (∫ z in 0..t, translateL z (hp.toLp p)) + translateL 0 (hf.toLp f) := by
    funext t
    exact (sub_eq_iff_eq_add.mp (translation_FTC hf hp hb he _ _))
  rw [hfun]
  have hc := translateL_cont (hp.toLp p)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def unitQ : ℝ → ℝ := qDensity 1 (3/4)

theorem unitQ_nonneg (x : ℝ) : 0 ≤ unitQ x :=
  qDensity_nonneg (by norm_num) (by norm_num) (by norm_num) x

theorem unitQ_measurable : Measurable unitQ := (hardDensity_measurable _ _).neg

def kernelLaw : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (unitQ z))

instance kernelLaw_probability : IsProbabilityMeasure kernelLaw := by
  constructor
  rw [kernelLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  obtain ⟨hi,he⟩ := qDensity_mass (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  unfold unitQ
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ unitQ_nonneg),he,ENNReal.ofReal_one]

theorem kernelLaw_integral (g : ℝ → ℝ) : (∫ z, g z ∂kernelLaw) = ∫ z, unitQ z * g z := by
  rw [kernelLaw,integral_withDensity_eq_integral_toReal_smul unitQ_measurable.ennreal_ofReal
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (unitQ_nonneg _),smul_eq_mul]

theorem weighted_translate_integrable (s : ℝ) (f : RealL2) :
    Integrable (fun z ↦ translateL (s*z) f) kernelLaw :=
  (integrable_const ‖f‖).mono'
    (((translateL_cont f).comp (continuous_const.mul continuous_id)).stronglyMeasurable.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ (translateL_norm _ _).le)

def kernelAverage (s : ℝ) : RealL2 →L[ℝ] RealL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z, translateL (s*z) f ∂kernelLaw
      map_add' := fun u v ↦ by
        simp only [map_add,integral_add (weighted_translate_integrable s u) (weighted_translate_integrable s v)]
      map_smul' := fun c f ↦ by simp only [map_smul,integral_smul,RingHom.id_apply] }
    1 (fun f ↦ by
      calc
        _ ≤ ∫ z, ‖translateL (s*z) f‖ ∂kernelLaw := norm_integral_le_integral_norm _
        _ = _ := by simp [translateL_norm])

def spectralMap (s : ℝ) : RealL2 →L[ℝ] RealL2 := ContinuousLinearMap.id ℝ RealL2 - kernelAverage s

def spectralValue (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - ∫ z, unitQ z * f (x+s*z)

theorem kernelAverage_norm (s : ℝ) (f : RealL2) : ‖kernelAverage s f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ z, ‖translateL (s*z) f‖ ∂kernelLaw := norm_integral_le_integral_norm _
    _ = _ := by simp [translateL_norm]

theorem spectralMap_norm (s : ℝ) (f : RealL2) : ‖spectralMap s f‖ ≤ 2*‖f‖ :=
  (norm_sub_le f (kernelAverage s f)).trans (by linarith [kernelAverage_norm s f])

theorem spectralMap_ae {f : ℝ → ℝ} (hb : boundedField f) (hf : MemLp f 2) (s : ℝ) :
    (spectralMap s (hf.toLp f) : ℝ → ℝ) =ᵐ[volume] spectralValue s f := by
  have hz : Measurable (fun z : ℝ ↦ s*z) := measurable_const.mul measurable_id
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (kernelAverage s (hf.toLp f)),hf.coeFn_toLp,
    translation_average_ae (μ := kernelLaw) hb hf hz] with x h₀ h₁ h₂
  change (hf.toLp f-kernelAverage s (hf.toLp f) : RealL2) x = _
  rw [h₀,Pi.sub_apply,h₁]
  change f x-(∫ z, translateL (s*z) (hf.toLp f) ∂kernelLaw : RealL2) x = _
  rw [h₂,kernelLaw_integral]
  rfl

theorem spectralMap_corr {f : ℝ → ℝ} (hb : boundedField f) (hf : MemLp f 2) (s : ℝ) :
    ‖spectralMap s (hf.toLp f)‖^2 = ∫ x, spectralValue s f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectralMap_ae hb hf s] with x hx
  simp [hx,sq]

theorem spectralMap_translate (s t : ℝ) (f : RealL2) :
    spectralMap s (translateL t f) = translateL t (spectralMap s f) := by
  change translateL t f-(∫ z, translateL (s*z) (translateL t f) ∂kernelLaw) =
    translateL t (f- ∫ z, translateL (s*z) f ∂kernelLaw)
  rw [map_sub,← (translateL t).integral_comp_comm (weighted_translate_integrable s f)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [← translateL_add,← translateL_add,add_comm]

end AquilaSpline

end
end
