import Conjectures.Tfc.Tf022Part01.ExponentPair
import Conjectures.Tfc.Tf022Part01.OriginalPotential
import Conjectures.Tfc.Tf022Part01.UniformMoments
open TfcTf000
namespace HardCap
theorem field_uniform {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) :
    ∃ Q C : ℝ, ∀ q : ℝ, Q≤q → ∀ u : Profile N,
      IsGroundState ⟨N,α,p,q⟩ u → ∀ x, |potential ⟨N,α,p,q⟩ u x|≤C := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  obtain ⟨r,s,t,v,hr,hs,ht,hv,h1,h2,hnear,hfar,hlo,slo⟩ := fixed_kernel_exponents hn0 ha han hp hp2
  let B := momentBound N α p
  refine ⟨max 2 (max (p*r) (p*s)), (kernelCost (rieszNearKernel N α) t+B/r)+
    (kernelCost (rieszFarKernel N α) v+B/s),?_⟩
  intro q hq u hu x
  have h2q := (le_max_left _ _).trans hq
  have hq' := (le_max_right _ _).trans hq
  exact original_two_rows hu.isAdmissible hu.isSolution.1 hr hs ht hv h1 h2 hnear hfar hlo
    ((le_max_left _ _).trans hq') slo ((le_max_right _ _).trans hq') (ground_uniform_moments hu hp1 h2q) x
end HardCap
