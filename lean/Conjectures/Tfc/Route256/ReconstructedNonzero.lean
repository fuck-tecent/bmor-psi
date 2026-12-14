import Conjectures.Tfc.Route256.ReconstructedMass
namespace GroundTilt
open MeasureTheory TfcRoute251
theorem reconstructed_nonzero (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) :
    ¬ ((fun x => amplitude c x ^ 2) =ᵐ[volume] fun _ => 0) := by
  intro hx
  have hzero : (∫ x : X3, |amplitude c x ^ 2|^2) = 0 := by
    calc _ = ∫ _ : X3, (0 : ℝ) := integral_congr_ae (by filter_upwards [hx] with x e; change amplitude c x^2 = 0 at e; simp [e])
         _ = 0 := by simp
  rw [(two_masses c).1] at hzero
  change 250 * Real.pi^2 * (∫ t, vI t * Route256Part02Helpers.YYFun c t ^ 4 ∂μI) = 0 at hzero
  have hi := (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hv (t : I) : 0 ≤ vI t := by dsimp [vI]; linarith [t.property.1]
  have hc : Continuous vI := by unfold vI; fun_prop
  have hint := Route256Part02Helpers.integrable_mu_of_continuous (hc.mul ((Route256Part02Helpers.continuous_YY_t c).pow 4))
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => mul_nonneg (hv t) (pow_nonneg (yy_nonnegative c h t) 4)) hint).mp hi
  apply h.1
  funext i
  have hr := congrFun h.2.1 i
  change cf (ns (field 5 c)) i / ((i : ℝ)+1) - c i = 0 at hr
  have hn : cf (ns (field 5 c)) i = 0 := by
    unfold cf
    calc _ = ∫ _ : I, (0 : ℝ) ∂μI := integral_congr_ae (by
           filter_upwards [hz] with t ht
           change vI t * Route256Part02Helpers.YYFun c t ^ 4 = 0 at ht
           rw [ns_value c h]
           rcases mul_eq_zero.mp ht with e | e
           · simp [e]
           · simp [pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp e])
         _ = 0 := by simp
  rw [hn,zero_div,zero_sub,neg_eq_zero] at hr
  exact hr
end GroundTilt
