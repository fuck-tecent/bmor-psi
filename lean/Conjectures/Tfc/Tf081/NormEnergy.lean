import Conjectures.Tfc.Tf081.NormLaw
import Conjectures.Tfc.Tf081.NormInt

open MeasureTheory TF082Q TfcTf000
open TfcTf000.AlphaZero
/- Two-moment normalization, extending the argument of Tf080 to variable k. -/
namespace TF081
noncomputable section
variable {k e t : ℝ} {u v : X → ℝ}

set_option maxHeartbeats 500000 in
theorem norm_diff (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e<1/2) (ht : 0<t) (hu : IsGroundState (params k e t) u)
    (hv : IsGroundState (params k e t) v)
    (wu : RadialBoundary.WeakRadialWitness u) (wv : RadialBoundary.WeakRadialWitness v) :
    let f := normF k e t u
    let g := normF k e t v
    let h := fun x => f x-g x
    Integrable (fun z : X × X => rieszKernel 3 (k*e^2) (z.1-z.2)*h z.1*h z.2)
      (volume.prod volume) ∧
    Integrable (fun x => sec k e t (f x) (g x)*h x^2) volume ∧
    (∫ z : X × X, rieszKernel 3 (k*e^2) (z.1-z.2)*h z.1*h z.2 ∂volume.prod volume) =
      TF081.quotient k e t f * ∫ x, sec k e t (f x) (g x)*h x^2 := by
  intro f g h
  let K := rieszKernel 3 (k*e^2)
  let C := interact (k*e^2) f
  let F := fun z : X × X => K (z.1-z.2)*h z.1*h z.2
  let S := fun x => sec k e t (f x) (g x)*h x^2
  have ha := hu.isAdmissible
  have iu := norm_adm hu
  have iv := norm_adm hv
  have hF : Integrable F (volume.prod volume) := diffInt ha iu iv
  have hC : 0<C := by
    unfold C f normF
    rw [interact_abs]
    exact iu.interaction_pos ha (normalizedProfile_nonzero ha hu.isPohozaevCompetitor.1
      hu.isPohozaevCompetitor.2.1)
  have hid : (fun x => ∫ y, F (x,y)) =ᵐ[volume] (fun x => C * S x) := by
    filter_upwards [iu.potential_integrable_ae ha,iv.potential_integrable_ae ha,
      norm_law hk hk' he he' ht hu wu,norm_law hk hk' he he' ht hv wv] with x i j law1 law2
    calc
      _ = ((∫ y, K (x-y)*f y) - (∫ y, K (x-y)*g y))*h x := by
        rw [← integral_sub (show Integrable (fun y => K (x-y)*f y) volume from i)
          (show Integrable (fun y => K (x-y)*g y) volume from j), ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [F,h]
        ring
      _ = (C*Phi k e t (f x)-C*Phi k e t (g x))*h x := by
        rw [← norm_common hk hk' he he' ht hu hv] at law2
        exact congrArg (· * h x) (congrArg₂ (· - ·) law1 law2)
      _ = _ := by
        unfold S h
        rw [sq,← mul_assoc (sec _ _ _ _ _),sec_mul]
        ring
  have hS := hF.integral_prod_left.congr hid
  refine ⟨hF,?_,?_⟩
  · simpa only [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] using hS.const_mul C⁻¹
  · rw [integral_prod _ hF,integral_congr_ae hid,integral_const_mul]
    exact congrArg (· * ∫ x, S x) (norm_moments hk hk' he he' ht hu).2.2.1

end
end TF081
