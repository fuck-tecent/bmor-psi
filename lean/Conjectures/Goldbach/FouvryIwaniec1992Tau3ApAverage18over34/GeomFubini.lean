import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomAction

noncomputable section

namespace Dwork.Tau.Mean.Geom

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrable_μ_iff {F : Point → E} :
    Integrable F μ ↔ Integrable (fun w : Point => |w.1| • F w) := by
  unfold μ
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal]

theorem integral_μ_weight (F : Point → E) :
    ∫ w, F w ∂μ = ∫ w : Point, |w.1| • F w := by
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal]

theorem integral_μ_triple {F : Point → E} (hF : Integrable F μ) :
    ∫ w, F w ∂μ = ∫ u : ℝ, ∫ y : ℝ, ∫ x : ℝ, |u| • F (u,y,x) := by
  have hm := integrable_μ_iff.mp hF
  rw [integral_μ_weight, Measure.volume_eq_prod, integral_prod _ hm]
  apply integral_congr_ae
  filter_upwards [hm.prod_right_ae] with u hu
  exact integral_prod _ hu

theorem integral_μ {F : Point → E} (hF : Integrable F μ) :
    ∫ w, F w ∂μ = ∫ u : ℝ, |u| • ∫ y : ℝ, ∫ x : ℝ, F (u,y,x) := by
  rw [integral_μ_triple hF]
  simp only [integral_smul]

theorem integral_μ_eq (G : Point → ℂ) (hG : Integrable G μ) :
    ∫ w, G w ∂μ = ∫ u : ℝ, ∫ y : ℝ, ∫ x : ℝ, ((|u| : ℝ) : ℂ) * G (u,y,x) := by
  simpa only [Complex.real_smul] using integral_μ_triple hG

end Dwork.Tau.Mean.Geom
