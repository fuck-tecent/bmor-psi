import Conjectures.Tfc.Tf022Part01.InversionJacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open TfcTf000 MeasureTheory Filter Topology Set
namespace CriticalScale
noncomputable def radialFraction {N : ℕ} (t : ℝ) (x : Space N) : ℝ :=
  ‖x‖^2/(‖x‖^2+Real.exp t)
theorem radius_balance {N : ℕ} (hn : 1≤N) {g : Profile N} (hg : Integrable g (lebesgue N))
    (hpos : 0<∫ x, g x ∂lebesgue N) :
    ∃ R : ℝ, 0<R ∧ (∫ x, (‖x‖^2/(‖x‖^2+R^2))*g x ∂lebesgue N)=(∫ x, g x ∂lebesgue N)/2 := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let F := fun t => ∫ x, radialFraction t x*g x ∂lebesgue N
  let J := ∫ x, g x ∂lebesgue N
  have bound t x : ‖radialFraction t x*g x‖≤‖g x‖ := by
    have hf : 0≤radialFraction t x := by unfold radialFraction; positivity
    rw [norm_mul,Real.norm_of_nonneg hf]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (div_le_one (by positivity : 0<‖x‖^2+Real.exp t)).2 (le_add_of_nonneg_right (Real.exp_pos t).le)
  have meas t : AEStronglyMeasurable (fun x => radialFraction t x*g x) (lebesgue N) := by
    apply AEStronglyMeasurable.mul _ hg.aestronglyMeasurable
    exact ((continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
      (fun x => (by positivity : 0<‖x‖^2+Real.exp t).ne')).aestronglyMeasurable
  have pass {L : Filter ℝ} [L.IsCountablyGenerated] {h : Profile N}
      (hh : ∀ᵐ x ∂lebesgue N, Tendsto (fun t => radialFraction t x*g x) L (𝓝 (h x))) :
      Tendsto F L (𝓝 (∫ x, h x ∂lebesgue N)) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall meas)
      (Eventually.of_forall fun t => ae_of_all _ (bound t)) hg.norm hh
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => pass (ae_of_all _ fun x =>
    ((continuous_const.div (continuous_const.add Real.continuous_exp) (fun t => (by positivity : 0<‖x‖^2+Real.exp t).ne')).continuousAt.tendsto.mul_const (g x)))
  have hlow : Tendsto F atTop (𝓝 0) := by
    have hh (x : Space N) : Tendsto (fun t => radialFraction t x*g x) atTop (𝓝 ((0:ℝ)*g x)) :=
      ((tendsto_const_nhds (x:=‖x‖^2)).div_atTop (tendsto_atTop_mono (fun t => le_add_of_nonneg_left (sq_nonneg ‖x‖)) Real.tendsto_exp_atTop)).mul_const _
    simpa using pass (ae_of_all _ hh)
  have hup : Tendsto F atBot (𝓝 J) := by
    apply pass
    have hne : ∀ᵐ x ∂lebesgue N, x≠0 := volume.ae_ne _
    filter_upwards [hne] with x hx
    have hz := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
    have h₁ := (tendsto_const_nhds (x:=‖x‖^2)).div (Real.tendsto_exp_atBot.const_add (‖x‖^2)) (by simpa using hz)
    simpa only [Pi.div_apply,radialFraction,add_zero,div_self hz,one_mul] using h₁.mul_const (g x)
  obtain ⟨t,ht⟩ := intermediate_value_univ₂_eventually₂ hc (continuous_const (y:=J/2))
    ((hlow.eventually (eventually_lt_nhds (half_pos hpos))).mono fun _ h => h.le)
    ((hup.eventually (eventually_gt_nhds (half_lt_self hpos))).mono fun _ h => h.le)
  exact ⟨Real.sqrt (Real.exp t),Real.sqrt_pos.2 (Real.exp_pos _),by simpa only [F,J,radialFraction,Real.sq_sqrt (Real.exp_pos t).le] using ht⟩
end CriticalScale
