import Conjectures.Tfc.Route256.NoPeriod
import Conjectures.Tfc.Route256.ReconstructedNonzero
namespace GroundTilt
open TfcRoute251 MeasureTheory
theorem amplitude_even (c : Fin 5 → ℝ) (x : X3) : amplitude c (-x) = amplitude c x := by
  simp [amplitude,vfFun,tpFun,norm_neg]
theorem amplitude_continuous (c : Fin 5 → ℝ) : Continuous (amplitude c) :=
  Route254Helpers.continuous_vfFun.mul ((Route256Part02Helpers.continuous_YY_t c).comp Route254Helpers.continuous_tpFun)
theorem amplitude_period {c : Fin 5 → ℝ} (hc : Route256Part02Helpers.legalFun c)
    {a : X3} (hp : Function.Periodic (amplitude c) a) : a = 0 := by
  let Y : C(I,ℝ) := ⟨_,Route256Part02Helpers.continuous_YY_t c⟩
  have hn : ∃ x, amplitude c x ≠ 0 := by
    by_contra! h
    exact reconstructed_nonzero c hc (ae_of_all _ (fun x => by simp [h]))
  obtain ⟨x,hx⟩ := hn
  apply no_period ‖Y‖ _ hx hp
  intro z
  have hv : 0 < 1+‖z‖^2/100 := by positivity
  change |(1+‖z‖^2/100)⁻¹*Y (tpFun z)| * (1+‖z‖^2/100) ≤ ‖Y‖
  rw [abs_mul,abs_of_pos (inv_pos.mpr hv),mul_right_comm,inv_mul_cancel₀ hv.ne',one_mul]
  exact Y.norm_coe_le_norm _
theorem translate_center {c d : Fin 5 → ℝ} (hc : Route256Part02Helpers.legalFun c) (hd : Route256Part02Helpers.legalFun d)
    {a : X3} (he : (fun x => amplitude c x^2) =ᵐ[volume] (fun x => amplitude d (x-a)^2)) : a = 0 := by
  have hcont := (amplitude_continuous d).comp (continuous_id.sub (continuous_const (y := a)))
  have eq := Measure.eq_of_ae_eq he ((amplitude_continuous c).pow 2) (hcont.pow 2)
  have nn (b : Fin 5 → ℝ) (hb : Route256Part02Helpers.legalFun b) (z : X3) : 0 ≤ amplitude b z :=
    mul_nonneg ((vfFun_eq_vFun z).symm ▸ (vFun_pos z).le) (yy_nonnegative b hb _)
  have h (x : X3) : amplitude c x = amplitude d (x-a) := by
    have e : amplitude c x^2 = amplitude d (x-a)^2 := congrFun eq x
    nlinarith [nn c hc x,nn d hd (x-a)]
  have hp : Function.Periodic (amplitude d) (a+a) := by
    intro x
    calc amplitude d (x+(a+a)) = amplitude d (-(x+(a+a))) := (amplitude_even _ _).symm
         _ = amplitude c (-(x+a)) := by rw [h]; congr 1; abel
         _ = amplitude c (x+a) := amplitude_even _ _
         _ = amplitude d x := by rw [h,add_sub_cancel_right]
  have hz := amplitude_period hd hp
  have h2 : (2:ℝ) • a = 0 := by simpa [two_smul] using hz
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
end GroundTilt
