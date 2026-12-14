import Conjectures.Tfc.Route256.RadialRecovery
import Conjectures.Tfc.Route256.DensitySpaces
import Conjectures.Tfc.Tf000.OriginalRearrangement
namespace GroundTilt
open TfcRoute251 TfcTf000 OriginalRearrangement MeasureTheory Set
theorem representative {f v : Profile 3} (h : IsSymmetricDecreasingRearrangement f v) :
    ∃ k : ℝ → ℝ, radialGood k ∧ radialFn k =ᵐ[volume] rootProfile v := by
  obtain ⟨g,hg,hn,hv⟩ := h.target_radial
  let k (r : ℝ) := if 0 < r then (g r)^(2/3:ℝ) else 0
  have hk : AntitoneOn k (Ioi 0) := by
    intro r hr t ht hrt
    change (if 0 < t then _ else _) ≤ (if 0 < r then _ else _)
    rw [if_pos (show 0<t from ht),if_pos (show 0<r from hr)]
    exact Real.rpow_le_rpow (hn t ht) (hg hr ht hrt) (by norm_num)
  have meas : Measurable k := by
    apply measurable_of_restrict_of_restrict_compl (s := Ioi (0:ℝ)) measurableSet_Ioi
    · exact (show Antitone ((Ioi (0:ℝ)).restrict k) from fun x y he => hk x.property y.property he).measurable
    · have eq : (Ioi (0:ℝ))ᶜ.domRestrict k = fun _ => 0 := by
        funext x
        exact if_neg x.property
      rw [eq]; exact measurable_const
  refine ⟨k,⟨meas,hk,?_⟩,?_⟩
  · intro r hr; dsimp only [k]; rw [if_pos hr]; exact Real.rpow_nonneg (hn r hr) _
  · filter_upwards [volume.ae_ne (0:X3)] with x hx
    change (if 0 < ‖x‖ then _ else _) = (v x)^(2/3:ℝ)
    rw [if_pos (norm_pos_iff.mpr hx),hv x hx]
end GroundTilt
