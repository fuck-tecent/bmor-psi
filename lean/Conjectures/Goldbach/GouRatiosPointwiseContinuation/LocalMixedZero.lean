import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ReciprocalKernel
open scoped Topology
open Filter
namespace GouLocalMixedZero
noncomputable section

theorem mixed_hasDerivAt (F:ℂ→ℂ→ℂ) (g:ℂ→ℂ) (d:ℂ)
    (hg:HasDerivAt g d 0) (hg0:g 0=0)
    (hFu:∀ᶠ v:ℂ in 𝓝 0,DifferentiableAt ℂ (fun u=>F u v) 0)
    (hFv:DifferentiableAt ℂ (fun v=>F 0 v) 0) :
    HasDerivAt (fun v:ℂ=>deriv (fun u:ℂ=>F u v*g u*g v) 0) (F 0 0*d^2) 0 := by
  have he : (fun v:ℂ=>deriv (fun u:ℂ=>F u v*g u*g v) 0) =ᶠ[𝓝 0] (fun v:ℂ=>F 0 v*d*g v) := by
    filter_upwards [hFu] with v hv
    have hh:=((hv.hasDerivAt.mul hg).mul_const (g v)).deriv
    simpa [hg0] using hh
  have hh:=(hFv.hasDerivAt.mul_const d).mul hg
  change HasDerivAt (fun v:ℂ=>F 0 v*d*g v) _ 0 at hh
  have hh' : HasDerivAt (fun v:ℂ=>F 0 v*d*g v) (F 0 0*d^2) 0 := by
    simpa [Pi.mul_apply,hg0,pow_two,mul_assoc] using hh
  exact hh'.congr_of_eventuallyEq he

theorem reflected_hasDerivAt (q:ℕ) (F:ℂ→ℂ→ℂ)
    (hFu:∀ᶠ v:ℂ in 𝓝 0,DifferentiableAt ℂ (fun u=>F u v) 0)
    (hFv:DifferentiableAt ℂ (fun v=>F 0 v) 0) :
    HasDerivAt (fun v:ℂ=>deriv (fun u:ℂ=>F u v*
      GouReciprocalKernel.invZetaQ q (1-u)*GouReciprocalKernel.invZetaQ q (1-v)) 0)
      (F 0 0/(GouReciprocalKernel.finiteEuler q 1)^2) 0 := by
  have hh:=mixed_hasDerivAt F (fun u=>GouReciprocalKernel.invZetaQ q (1-u))
    (-(GouReciprocalKernel.finiteEuler q 1)⁻¹)
    (GouReciprocalKernel.reflected_reciprocal_hasDerivAt_zero q) (by simp) hFu hFv
  simpa [div_eq_mul_inv] using hh

end
end GouLocalMixedZero
