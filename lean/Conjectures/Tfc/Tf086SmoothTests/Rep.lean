import Mathlib
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open MeasureTheory Filter Set Metric
noncomputable section
namespace Tf086Main

theorem measurable_rep (h : (EuclideanSpace ℝ (Fin 3)) → ℝ) (hm : AEMeasurable h volume)
    (hrad : ∃ g : ℝ → ℝ, ∀ᵐ x, h x = g ‖x‖) :
    ∃ hr : ℝ → ℝ, Measurable hr ∧ ∀ᵐ x, h x = hr ‖x‖ := by
  obtain ⟨g,hg⟩ := hrad
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have mp := ν.measurePreserving_homeomorphUnitSphereProd
  have ha : ∀ᵐ x ∂ν, hm.mk h x = g ‖x‖ :=
    (hm.ae_eq_mk.symm.trans hg)
  rw [← restrict_compl_singleton (μ := ν) 0,
    ae_restrict_iff_subtype (measurableSet_singleton _).compl] at ha
  have hb : ∀ᵐ z ∂(ν.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1))),
      hm.mk h (z.2.val • (z.1.val : (EuclideanSpace ℝ (Fin 3)))) = g z.2.val := by
    rw [← mp.map_eq, (Homeomorph.measurableEmbedding _).ae_map_iff]
    filter_upwards [ha] with x hx
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply,
      homeomorphUnitSphereProd_apply_snd_coe]
    exact hx
  have : NeZero ν.toSphere := ⟨ν.toSphere_ne_zero⟩
  obtain ⟨w,hw⟩ := (Measure.ae_ae_of_ae_prod hb).exists
  refine ⟨fun t => hm.mk h (t • (w.val : (EuclideanSpace ℝ (Fin 3)))),hm.measurable_mk.comp (by fun_prop),?_⟩
  have hu : ∀ᵐ x ∂ν, g ‖x‖ = hm.mk h (‖x‖ • (w.val : (EuclideanSpace ℝ (Fin 3)))) := by
    rw [← restrict_compl_singleton (μ := ν) 0,
      ae_restrict_iff_subtype (measurableSet_singleton _).compl]
    have hv := mp.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae hw)
    filter_upwards [hv] with x hx
    simpa only [homeomorphUnitSphereProd_apply_snd_coe] using hx.symm
  filter_upwards [hg,hu] with x hx hy
  exact hx.trans hy

end Tf086Main
