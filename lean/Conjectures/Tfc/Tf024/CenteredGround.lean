import Conjectures.Tfc.Tf024.ContinuousGround
import Conjectures.Tfc.Tf024.PeakAtOrigin
import Conjectures.Tfc.Tf000.OriginalSymmetry
open TfcTf000 RadialBoundary MeasureTheory Set
namespace HardCap
theorem centered_ground {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : a.p<2) :
    ∃ (z : Space a.N) (v : Profile a.N), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
      Continuous v ∧ (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v =ᵐ[lebesgue a.N] fun x => f ‖x‖) ∧
      IsGroundState a v ∧ (∀ x, 0<v x) ∧ (∀ᵐ x ∂lebesgue a.N, v x≤v 0) := by
  obtain ⟨w,hw,⟨z,hz⟩,⟨ww⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  obtain ⟨v,hv,he,pos⟩ := continuous_ground hw hp
  let wv : WeakRadialWitness v := { ww with ae_eq := he.symm.trans ww.ae_eq }
  have hc := center_profile h.isAdmissible.1 hv wv
  have hm : MeasurePreserving (fun x : Space a.N => x+z) (lebesgue a.N) (lebesgue a.N) :=
    measurePreserving_add_right volume z
  refine ⟨z,v,?_,hv,hc.1,(isGroundState_congr_ae he).1 hw,pos,hc.2⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hz,he] with x hx hvx
  change g (x+z)=w (x+z-z) at hx
  simpa using hvx.symm.trans (show w x = g (x+z) by simpa using hx.symm)
end HardCap
