import Conjectures.Goldbach.Anon16Fermat5p19.UnitAngle

noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical
namespace Fermat519.Angle
variable {K : Type*} [Field K] [NumberField K]

theorem avg_bound {f : logSpace K → ℂ} {C : ℝ} (h : ∀ x ∈ dom K, ‖f x‖ ≤ C) :
    ‖avg f‖ ≤ C := by
  rw [avg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vol_pos K).le]
  rw [inv_mul_le_iff₀ (vol_pos K),mul_comm]
  exact norm_setIntegral_le_of_norm_le_const (dom_finite K) h

theorem avg_bound_sub_one {f : logSpace K → ℂ} {C : ℝ} (hf : Continuous f)
    (h : ∀ x ∈ dom K, ‖f x - 1‖ ≤ C) : ‖avg f - 1‖ ≤ C := by
  have he := avg_sub hf (continuous_const (y := (1:ℂ)))
  rw [avg_const] at he
  rw [← he]
  exact avg_bound h

theorem avg_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → logSpace K → ℂ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun t => avg (f t)) := by
  have hi := continuous_parametric_integral_of_continuous
    (μ := volume.restrict (dom K)) hf (dom_compact K)
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    Set.inter_eq_right.mpr subset_closure] at hi
  exact continuous_const.mul hi

theorem avg_continuousOn {f : ℝ → logSpace K → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun t => avg (f t)) (Set.Ioi 0) := by
  have : LocallyCompactSpace (Set.Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  let g : Set.Ioi (0:ℝ) → logSpace K → ℂ := fun t => f t.val
  have hg : Continuous (Function.uncurry g) :=
    hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun x => ⟨x.1.property,Set.mem_univ _⟩)
  exact continuousOn_iff_continuous_domRestrict.mpr (avg_continuous hg)

theorem unfold_periodized {f : logSpace K → ℂ} (hf : Integrable f) :
    (∫ x in dom K, ∑' u : unitLattice K, f (u.val+x)) = ∫ x, f x := by
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  rw [(dom_fd K).integral_eq_tsum'' f hf]
  refine integral_tsum ?_ ?_
  · intro u
    exact (hf.1.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume u.val).quasiMeasurePreserving).restrict
  · have he := (dom_fd K).lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)
    exact he ▸ hf.2.ne

theorem avg_periodized {f : logSpace K → ℂ} (hf : Integrable f) :
    avg (fun x => ∑' u : unitLattice K, f (u.val+x)) =
      (volume.real (dom K) : ℂ)⁻¹ * ∫ x, f x := by rw [avg, unfold_periodized hf]

end Fermat519.Angle
