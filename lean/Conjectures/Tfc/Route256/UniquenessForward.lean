import Conjectures.Tfc.Route256.GroundMinimum
import Conjectures.Tfc.Route256.AmplitudeTranslate
import Conjectures.Tfc.Route256.UniqueCoefficients
import Conjectures.Tfc.Route256.WidthSingleton
namespace GroundTilt
open TfcRoute251 Route256Part02Helpers MeasureTheory Set
def minSet := {c ∈ K0Set | AFun c = sInf (AFun '' K0Set)}
theorem minSet_compact : IsCompact minSet := isCompact_K0.inter_right (isClosed_eq continuous_A continuous_const)
theorem translate_unique_implies_width {j : X3 → ℝ} (hj : groundFun j) (hd : decFun 0 j)
    (h : ∀ u v, groundFun u → groundFun v → ∃ a : X3, ∀ᵐ x ∂volume, u x = v (x-a)) :
    ∀ i, sSup ((fun x : Fin 5 → ℝ => x i) '' minSet) = sInf ((fun x : Fin 5 → ℝ => x i) '' minSet) := by
  obtain ⟨z,hz,hm,_⟩ := centered_to_argmin hj hd
  apply (width_zero_iff minSet ⟨z,hz,hm⟩ minSet_compact).2
  intro c hc d hh
  obtain ⟨gc,ec⟩ := argmin_ground hj hd hc.1 hc.2
  obtain ⟨gd,ed⟩ := argmin_ground hj hd hh.1 hh.2
  obtain ⟨a,ha⟩ := h _ _ gc gd
  have h0 := translate_center hc.1.1 hh.1.1 ha
  subst a
  simp only [sub_zero] at ha
  apply unique_coefficients ec
  filter_upwards [ed] with x hx
  exact (show potentialFun (fun x => amplitude c x^2) x = potentialFun (fun x => amplitude d x^2) x by
    unfold TfcRoute251.potentialFun
    apply integral_congr_ae
    filter_upwards [ha] with y hy
    rw [hy]).trans hx
end GroundTilt
