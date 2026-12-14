import Conjectures.Tfc.Route251.Part4Ground
import Conjectures.Tfc.Route256.GroundBand
import Conjectures.Tfc.Route256.GroundCap
namespace GroundTilt
open TfcRoute251 MeasureTheory
theorem ground_feasible {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u) :
    ∃ c ∈ Route256Part02Helpers.K0Set, embedFun u (field 5 c) ∧
        Route256Part02Helpers.AFun c = 7 * TfcRoute251.EFun u := by
  obtain ⟨c,hr,he⟩ := conjunct5 u hu hd
  have hru := ground_eq_reconstruction hu c he
  have hA := (two_masses c).1.symm.trans (integral_congr_ae (hru.mono (fun x hx => congrArg (fun z : ℝ => |z|^(2:ℕ)) hx.symm)))
  have hB := (two_masses c).2.symm.trans (integral_congr_ae (hru.mono (fun x hx => congrArg (fun z : ℝ => |z|^(4:ℝ)) hx.symm)))
  obtain ⟨h2,h4,_⟩ := ground_nehari_bounds hu
  have ha := hA.trans h2
  have hb := hB.trans h4
  have hn : c ≠ 0 := by
    intro hz
    subst c
    apply hu.1.2.2.1
    filter_upwards [hru] with x hx
    have heq := field_polynomial 0 x
    change vfFun x * Route256Part02Helpers.field5 0 (tpFun x) = phi (amplitude 0 x) at heq
    rw [Route256Part02Helpers.field5_zero] at heq
    have hzero : phi (amplitude 0 x) = phi 0 := by simpa [phi] using heq.symm
    change u x = 0
    rw [hx,phi_strictMono.injective hzero]
    norm_num
  refine ⟨c,⟨⟨hn,hr,ground_band hu hd _ he,?_⟩,?_⟩,he,ha⟩
  · linarith
  · rw [ha]; exact ground_cap hu
end GroundTilt
