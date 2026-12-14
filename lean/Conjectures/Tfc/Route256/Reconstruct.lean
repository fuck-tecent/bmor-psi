import Conjectures.Tfc.Route251.Part4Band
import Conjectures.Tfc.Route256.PhysicalGap
import Conjectures.Tfc.Route256.ResidualField
namespace GroundTilt
open MeasureTheory TfcRoute251
open scoped Topology
noncomputable def amplitude (c : Fin 5 → ℝ) (x : X3) : ℝ := vfFun x * Route256Part02Helpers.YYFun c (tpFun x)
theorem yy_nonnegative (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) (t) :
    0 ≤ Route256Part02Helpers.YYFun c t := by
  have hf := (h.2.2.1 t).1
  have he := Route256Part02Helpers.phiV_inv (vI t) (field 5 c t)
  have hm := Route256Part02Helpers.strictMono_phiV (vI t)
  apply hm.le_iff_le.mp
  change Route256Part02Helpers.phiV (vI t) 0 ≤ Route256Part02Helpers.phiV (vI t) (Route256Part02Helpers.YYFun c t)
  rw [show Route256Part02Helpers.phiV (vI t) (Route256Part02Helpers.YYFun c t) = field 5 c t from he]
  simpa [Route256Part02Helpers.phiV] using (show 0 ≤ field 5 c t from hf)
theorem ns_value (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) (t : I) :
    ns (field 5 c) t = 5*vI t*(Route256Part02Helpers.YYFun c t)^3 := by
  have eqn : Route256Part02Helpers.YYFun c t+(vI t)^4*(Route256Part02Helpers.YYFun c t)^5 = field 5 c t := Route256Part02Helpers.phiV_inv _ _
  obtain ⟨hn,h1,h2⟩ := h.2.2.1 t
  change 0 ≤ field 5 c t at hn
  have hv : 0 ≤ vI t := by dsimp [vI]; linarith [t.property.1]
  have hv1 : vI t ≤ 1 := by dsimp [vI]; linarith [t.property.2]
  have hb1 : |vI t*field 5 c t| ≤ 3 := by rw [abs_of_nonneg (mul_nonneg hv hn)]; exact h1
  have hb2 : |(1-vI t)*field 5 c t| ≤ 12/25 := by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hv1) hn)]; exact h2
  change Route256Part02Helpers.srcFun t (field 5 c t) = _
  rw [←eqn]
  apply src_physical
  · exact (show |vI t * (Route256Part02Helpers.YYFun c t+(vI t)^4*(Route256Part02Helpers.YYFun c t)^5)| ≤ 3 by rwa [eqn])
  · exact (show |(1-vI t)*(Route256Part02Helpers.YYFun c t+(vI t)^4*(Route256Part02Helpers.YYFun c t)^5)| ≤ 12/25 by rwa [eqn])
theorem v_tp (x : X3) : vI (tpFun x) = vfFun x := by
  have hv0 := vFun_pos x
  have hv1 := vFun_le_one x
  rw [tpFun_eq_clampI,vfFun_eq_vFun]
  have hs : SFun x 3 = 2*vFun x-1 := rfl
  dsimp only [vI]
  rw [clampI_of_mem (show SFun x 3 ∈ I from ⟨by linarith,by linarith⟩),hs]
  ring
theorem reconstructed_potential (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) (x : X3) :
    potentialFun (fun z => amplitude c z ^ 2) x = vfFun x * field 5 c (tpFun x) := by
  let W := field 5 c
  let g := nsC W
  have hg (z : X3) : |amplitude c z ^ 2| ^ ((3 : ℝ)/2) =
      vFun z ^ 2 * g (clampI (SFun z 3)) / 5 := by
    have hv : 0 ≤ vfFun z := (vfFun_eq_vFun z).symm ▸ (vFun_pos z).le
    have hz : 0 ≤ amplitude c z := mul_nonneg hv (yy_nonnegative c h _)
    rw [abs_of_nonneg (sq_nonneg _),←Real.rpow_natCast (amplitude c z) 2,←Real.rpow_mul hz]
    norm_num
    change _ = vFun z ^ 2 * ns (field 5 c) (clampI (SFun z 3)) / 5
    rw [←tpFun_eq_clampI,ns_value c h,v_tp,←vfFun_eq_vFun]
    unfold amplitude
    ring
  unfold potentialFun
  simp_rw [KFun_eq,hg]
  have fm : Measurable (fun z : Y4 => g (clampI (z 3))) :=
    g.continuous.measurable.comp (continuous_clampI.measurable.comp (by fun_prop))
  calc
    _ = ∫ y : X3, (vFun y^2*g (clampI (SFun y 3))/5)/(2*Real.pi^2*‖x-y‖^2) := by
      congr 1; funext y; ring
    _ = _ := by
      rw [V2F3_potential_eq (f := fun z => g (clampI (z 3))) fm x,sphere_zonal_eq_Kzonal g (SFun_mem_sphere x)]
      have hf := congrArg (fun (v : Field) => v (tpFun x)) (field_integral_equation c h.2.1)
      rw [←tpFun_eq_clampI,←vfFun_eq_vFun]
      exact congrArg (vfFun x * ·) hf.symm
end GroundTilt
