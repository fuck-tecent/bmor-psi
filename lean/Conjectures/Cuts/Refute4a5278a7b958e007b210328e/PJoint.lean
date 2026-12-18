import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ProjectDefs

open MeasureTheory Set
noncomputable section

namespace Shift18

theorem joint {L : ℝ} {f : ℝ → ℂ → ℂ} {W : ℂ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (seg ×ˢ D L))
    (hi : IntegrableOn W (D L))
    (hl : ∀ z ∈ D L, IntegrableOn (fun σ => alog f (σ,z)) seg ∧
      (∫ σ in seg, |alog f (σ,z)|) ≤ W z) :
    Integrable (alog f) (law L) ∧ (∫ p, |alog f p| ∂law L) ≤ ∫ z in D L, W z := by
  classical
  have hmD : MeasurableSet (D L) :=
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet
  have hmS : MeasurableSet seg := measurableSet_Icc
  have hm : MeasurableSet (seg ×ˢ D L) := hmS.prod hmD
  let g : ℝ × ℂ → ℂ := (seg ×ˢ D L).piecewise (Function.uncurry f) (fun _ => 0)
  have hg : Measurable g := by
    change Measurable ((seg ×ˢ D L).piecewise (Function.uncurry f) (fun _ => (0:ℂ)))
    exact hc.measurable_piecewise continuous_const.continuousOn hm
  have hf : AEStronglyMeasurable (alog f) (law L) := by
    have haux : Measurable (fun p => Real.log ‖g p‖) := Real.measurable_log.comp hg.norm
    refine haux.aestronglyMeasurable.congr ?_
    unfold law
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem hm] with p hp
    simp [g, hp, alog, Function.uncurry]
  have hf' : AEStronglyMeasurable (alog f)
      ((volume.restrict seg).prod (volume.restrict (D L))) := hf
  let Q (z : ℂ) := ∫ σ in seg, ‖alog f (σ,z)‖
  have hQm : AEStronglyMeasurable Q (volume.restrict (D L)) :=
    hf'.norm.prod_swap.integral_prod_right'
  have hQpos (z : ℂ) : 0 ≤ Q z :=
    integral_nonneg (fun _ => norm_nonneg _)
  have hbound : ∀ᵐ z ∂volume.restrict (D L), Q z ≤ W z := by
    filter_upwards [ae_restrict_mem hmD] with z hz
    simpa only [Q, Real.norm_eq_abs] using (hl z hz).2
  have hQ : Integrable Q (volume.restrict (D L)) :=
    hi.mono' hQm (by
      filter_upwards [hbound] with z hz
      simpa only [Real.norm_of_nonneg (hQpos z)] using hz)
  have hI : Integrable (alog f) (law L) := by
    rw [law, integrable_prod_iff' hf']
    exact ⟨by
      filter_upwards [ae_restrict_mem hmD] with z hz
      exact (hl z hz).1, hQ⟩
  refine ⟨hI, ?_⟩
  simp only [← Real.norm_eq_abs]
  rw [law, integral_prod_symm _ (show Integrable _ ((volume.restrict seg).prod
      (volume.restrict (D L))) from hI.norm)]
  exact integral_mono_ae hQ hi hbound

theorem proj_int {L : ℝ} {f : ℝ → ℂ → ℂ} (hf : Integrable (alog f) (law L)) :
    IntegrableOn (proj f) (D L) := by
  let g (p : ℝ × ℂ) := e (4*p.1)*(alog f p:ℂ)
  have hg : AEStronglyMeasurable g (law L) := by
    have he : Continuous (fun p : ℝ × ℂ => e (4*p.1)) := by unfold e; fun_prop
    have ha := Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact he.aestronglyMeasurable.mul ha
  have hI : Integrable g (law L) := by
    refine hf.mono hg (ae_of_all _ fun p => ?_)
    simp [g, e_norm, Complex.norm_real]
  exact hI.integral_prod_right

end Shift18
