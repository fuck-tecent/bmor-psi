import Conjectures.Tfc.Route256.BandLift
namespace GroundTilt
open TfcRoute251 MeasureTheory
theorem unique_field {u : X3 → ℝ} {W V : Field} (hw : embedFun u W) (hv : embedFun u V) : W = V := by
  have ae : (fun x : X3 => W (tpFun x)) =ᵐ[volume] (fun x => V (tpFun x)) := by
    filter_upwards [hw,hv] with x h1 h2
    exact mul_left_cancel₀ ((vfFun_eq_vFun x).symm ▸ (vFun_pos x).ne') (h1.symm.trans h2)
  have eq := Measure.eq_of_ae_eq ae (W.continuous.comp Route254Helpers.continuous_tpFun)
    (V.continuous.comp Route254Helpers.continuous_tpFun)
  ext t
  exact tp_closed (isClosed_eq W.continuous V.continuous) (fun x => congrFun eq x) t
theorem unique_coefficients {u : X3 → ℝ} {c d : Fin 5 → ℝ}
    (hc : embedFun u (field 5 c)) (hd : embedFun u (field 5 d)) : c = d := by
  have he := unique_field hc hd
  funext i
  exact ((field_spec c).1 i).symm.trans ((congrArg (fun W : Field => cf W i) he).trans ((field_spec d).1 i))
end GroundTilt
