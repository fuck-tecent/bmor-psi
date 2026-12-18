import Conjectures.TriangleLogSaving.SM12.JDefs
import Conjectures.TriangleLogSaving.SM12.JLog
import Conjectures.TriangleLogSaving.SM12.JKernel

open Filter MeasureTheory Set
noncomputable section
namespace Mesh12.Jensen

theorem cost_est {D : Set ℂ} (hD : IsCompact D) (f g : ℂ → ℂ)
    (hf : ∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hg : ∀ z ∈ D, AnalyticAt ℂ g z ∧ analyticOrderAt g z ≠ ⊤)
    {δ C : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) (_hC : 0 ≤ C)
    (hl : ∀ z ∈ D, ‖f z - g z‖ ≤ C)
    (hi : IntegrableOn (fun z => ‖f z‖^(-δ)) D)
    (hj : IntegrableOn (fun z => ‖g z‖^(-δ)) D) :
    cost D f g ≤ 1/δ * C^δ * ((∫ z in D, ‖f z‖^(-δ)) + (∫ z in D, ‖g z‖^(-δ))) := by
  obtain ⟨s, hs⟩ := roots hD hf
  obtain ⟨t, ht⟩ := roots hD hg
  have hzero (u : Finset ℂ) : ∀ᵐ z ∂volume.restrict D, z ∉ u := by
    rw [ae_iff]
    simpa using u.measure_zero (volume.restrict D)
  have hm : Integrable (fun z => ‖f z‖^(-δ) + ‖g z‖^(-δ)) (volume.restrict D) :=
    hi.add hj
  unfold cost
  rw [← integral_add hi hj, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
    (hm.const_mul (1/δ * C^δ)) ?_
  filter_upwards [ae_restrict_mem hD.isClosed.measurableSet, hzero s, hzero t] with z hz hzs hzt
  have hp : 0 < ‖f z‖ := norm_pos_iff.mpr (fun he => hzs ((hs z).mpr ⟨hz, he⟩))
  have hq : 0 < ‖g z‖ := norm_pos_iff.mpr (fun he => hzt ((ht z).mpr ⟨hz, he⟩))
  have hclose := (abs_norm_sub_norm_le (f z) (g z)).trans (hl z hz)
  refine (log_est_le hd h1 hp hq).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hclose hd.le) (by positivity)) (by positivity)

end Mesh12.Jensen
