import Conjectures.Goldbach.Anon16Fermat5p19.ThetaBound
import Conjectures.Goldbach.Anon16Fermat5p19.HeckeFE
namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
open Filter Set Asymptotics
variable {K : Type*} [Field K] [NumberField K]

lemma fracTheta_decay (I : Frac K) (r : ℝ) :
    (fun y => fracTheta I y - 1) =O[atTop] (fun y : ℝ => y ^ r) := by
  obtain ⟨s,hs,hc⟩ := uniform_scale I
  obtain ⟨d,hd,hmin⟩ := sqWt_min I hs
  let a := (Module.finrank ℚ K:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K)))
  have h : (fun y => fracTheta I y - 1) =O[atTop]
      (fun y : ℝ => Real.exp (-(π*d) * y^a)) := by
    refine IsBigO.of_bound (∑' z : (I : Submodule (𝓞 K) K), ‖archTerm s z.val‖) ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop ha).eventually
      (eventually_ge_atTop 2)] with y hy h2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Angle.avg_bound_sub_one (coneTheta_continuous I y) fun x hx =>
      idealTheta_bound I hs (scal_pos (Real.log y - Real.log (cNorm I)) x) h2 ?_ hmin
    intro v
    rw [scal_rpow I hy]
    exact mul_le_mul_of_nonneg_left (hc x hx v) (Real.rpow_pos_of_pos hy a).le
  refine h.trans (((isLittleO_exp_neg_mul_rpow_atTop
    (mul_pos Real.pi_pos hd) (r/a)).isBigO.comp_tendsto (tendsto_rpow_atTop ha)).congr'
      EventuallyEq.rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact (Real.rpow_mul hy.le a (r/a)).symm.trans (by rw [mul_div_cancel₀ _ ha.ne'])

def classData (K : Type*) [Field K] [NumberField K] :
    Fermat519.Hecke.ThetaData (ClassGroup (𝓞 K)) where
  θ := classTheta
  τ := partner K
  cont := fun c => fracTheta_cont (rep c)
  decay := fun c => fracTheta_decay (rep c)
  recur := classTheta_inv

end
end Fermat519.Mixed
