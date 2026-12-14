import Conjectures.Tfc.Route256.UniquenessForward
namespace GroundTilt
open TfcRoute251 MeasureTheory Set
theorem width_implies_centered_unique
    (h : ∀ i, sSup ((fun x : Fin 5 → ℝ => x i) '' minSet) = sInf ((fun x : Fin 5 → ℝ => x i) '' minSet))
    {u v : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u) (hv : groundFun v) (he : decFun 0 v) : u =ᵐ[volume] v := by
  obtain ⟨c,hc,hm,ec⟩ := centered_to_argmin hu hd
  obtain ⟨d,hh,hn,ed⟩ := centered_to_argmin hv he
  have hs := (width_zero_iff minSet ⟨c,hc,hm⟩ minSet_compact).1 h
  have eq : c = d := hs (show c ∈ minSet from ⟨hc,hm⟩) (show d ∈ minSet from ⟨hh,hn⟩)
  subst d
  exact (ground_eq_reconstruction hu c ec).trans (ground_eq_reconstruction hv c ed).symm
end GroundTilt
