import Conjectures.Tfc.Tf024.ContinuousField
import Conjectures.Tfc.Tf024.GroundPositive
import Conjectures.Tfc.Tf024.Response
open TfcTf000 MeasureTheory Filter
namespace HardCap
theorem continuous_ground {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (hp : a.p<2) :
    ∃ v : Profile a.N, Continuous v ∧ u =ᵐ[lebesgue a.N] v ∧ ∀ x, 0<v x := by
  let iso := responseIso (sub_pos.mpr hp) (sub_pos.mpr h.isAdmissible.q_gt_p)
  let V (x : Space a.N) : NNReal := ⟨potential a u x,(field_pos h x).le⟩
  have hc : Continuous V := (ground_continuous_potential h hp).subtype_mk _
  let v (x : Space a.N) : ℝ := (iso.symm (V x) : NNReal)
  refine ⟨v,continuous_subtype_val.comp (iso.symm.continuous.comp hc),?_,?_⟩
  · filter_upwards [ground_positive h hp,h.isSolution.2.2.2] with x hx he
    let z : NNReal := ⟨u x,hx.le⟩
    have eqn : iso z = V x := by
      apply Subtype.ext
      exact (RadialBoundary.boundaryNonlinearity_of_equation hx he).symm
    have hh := congrArg (fun t : NNReal => (t:ℝ)) (iso.symm_apply_apply z)
    rw [eqn] at hh
    exact hh.symm
  · intro x
    change 0 < ((iso.symm (V x) : NNReal) : ℝ)
    have hzero : iso 0=0 := by
      change (0:NNReal)^(2-a.p)+0^(a.q-a.p)=0
      rw [NNReal.zero_rpow (sub_pos.mpr hp).ne',NNReal.zero_rpow (sub_pos.mpr h.isAdmissible.q_gt_p).ne',add_zero]
    have hpos : iso 0<V x := by rw [hzero]; exact field_pos h x
    exact (show (0:NNReal) < iso.symm (V x) from ((iso.lt_symm_apply)).2 hpos)
end HardCap
