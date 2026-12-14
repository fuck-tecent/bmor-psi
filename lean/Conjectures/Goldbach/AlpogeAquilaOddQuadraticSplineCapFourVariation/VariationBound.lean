import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrderedIntegrals
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.EnergyStrata
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralIntegrable

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace Fit

def oneField (x : ℝ) := spectralSize 5 (stepDiff x B)/x

def twoField (s x : ℝ) := spectralSize s (stepDiff x (stepDiff s B))/x

def lastField (s : ℝ) := s^(-(17/12):ℝ)/s * ∫ x in Ioo 0 s, twoField s x

theorem oneField_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oneField x :=
  div_nonneg (spectralSize_nonneg _ _) hx

theorem twoField_nonneg (s : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ twoField s x :=
  div_nonneg (spectralSize_nonneg _ _) hx

theorem lastField_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lastField s :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg hs _) hs) (integral_nonneg_of_ae
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun x hx ↦ twoField_nonneg s hx.1.le)))

theorem marks_size_real {t s : ℝ} (hs : 0 < s) (F : ℝ → ℝ → ℝ)
    (hi : IntegrableOn (fun x ↦ spectralSize s (F x)/x) (Ioo 0 t)) :
    markIntegral t (fun x ↦ ENNReal.ofReal (weightBound s (F x))) =
      ENNReal.ofReal (spectrumConstant*s^(-(17/12):ℝ)*(∫ x in Ioo 0 t, spectralSize s (F x)/x)) := by
  let C := spectrumConstant*s^(-(17/12):ℝ)
  have he (x : ℝ) : weightBound s (F x)/x = C*(spectralSize s (F x)/x) := by unfold weightBound C; ring
  have hI : IntegrableOn (fun x ↦ weightBound s (F x)/x) (Ioo 0 t) := by
    simp_rw [he]
    exact hi.const_mul C
  rw [markIntegral_real _ (fun x _ ↦ weightBound_nonneg hs _) hI]
  simp_rw [he]
  rw [integral_const_mul]

theorem marks_two_real (hi : ∀ s ∈ Ioo (0:ℝ) 5, IntegrableOn (twoField s) (Ioo 0 s))
    (ho : IntegrableOn lastField (Ioo 0 5)) :
    markIntegral 5 (fun s ↦ markIntegral s (fun x ↦ ENNReal.ofReal (weightBound s (stepDiff x (stepDiff s B))))) =
      ENNReal.ofReal spectralTwo := by
  let L := fun s ↦ spectrumConstant*s^(-(17/12):ℝ)*(∫ x in Ioo 0 s, twoField s x)
  have he (s : ℝ) : L s/s = spectrumConstant*lastField s := by unfold L lastField; ring
  have hL (s : ℝ) (hs : s ∈ Ioo 0 5) : 0 ≤ L s := by
    apply mul_nonneg (mul_nonneg spectrumConstant_pos.le (Real.rpow_nonneg hs.1.le _))
    exact integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun x hx ↦ twoField_nonneg s hx.1.le))
  have hI : IntegrableOn (fun s ↦ L s/s) (Ioo 0 5) := by
    simp_rw [he]
    exact ho.const_mul _
  calc
    _ = markIntegral 5 (fun s ↦ ENNReal.ofReal (L s)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact congrArg (ENNReal.ofReal s⁻¹*·) (marks_size_real hs.1 (fun x ↦ stepDiff x (stepDiff s B)) (hi s hs))
    _ = _ := by
      rw [markIntegral_real L hL hI]
      simp_rw [he]
      rw [integral_const_mul]
      rfl

theorem marked_spectral_sum (h : floorEstimate) (h1 : IntegrableOn oneField (Ioo 0 5))
    (h2 : ∀ s ∈ Ioo (0:ℝ) 5, IntegrableOn (twoField s) (Ioo 0 s)) (ho : IntegrableOn lastField (Ioo 0 5)) :
    ∑' k, variation 1 profile k ≤ spectralNone+spectralOne+spectralTwo := by
  have h₁ : markIntegral 5 (fun x ↦ ENNReal.ofReal (weightBound 5 (stepDiff x B))) =
      ENNReal.ofReal spectralOne := marks_size_real (by norm_num) (fun x ↦ stepDiff x B) h1
  have h₀ : 0 ≤ spectralNone := weightBound_nonneg (by norm_num) B
  have ho₁ : 0 ≤ spectralOne := mul_nonneg (mul_nonneg spectrumConstant_pos.le (Real.rpow_nonneg (by norm_num) _))
    (integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun x hx ↦ oneField_nonneg hx.1.le)))
  have ho₂ : 0 ≤ spectralTwo := mul_nonneg spectrumConstant_pos.le
    (integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun s hs ↦ lastField_nonneg hs.1.le)))
  have hm := ordered_floor h
  rw [h₁,marks_two_real h2 ho] at hm
  change floorTotal 0 1 profile ≤ ENNReal.ofReal spectralNone + ENNReal.ofReal spectralOne +
    ENNReal.ofReal spectralTwo at hm
  rw [← ENNReal.ofReal_add h₀ ho₁,← ENNReal.ofReal_add (add_nonneg h₀ ho₁) ho₂] at hm
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [floorTotal_original zero_lt_one profile_contDiff,ENNReal.toReal_ofReal (add_nonneg (add_nonneg h₀ ho₁) ho₂)] at hh

end Fit
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

theorem variation_le_spectrum (hg : eventEstimate) :
    ∑' k, variation 1 profile k ≤ spectralNone+spectralOne+spectralTwo :=
  marked_spectral_sum (floor_from_event hg) one_mark_integrable
    (fun _ hs ↦ two_mark_inner_integrable hs.1 hs.2.le) two_mark_outer_integrable

end Fit
end AquilaSpline

end
end
