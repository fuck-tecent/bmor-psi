import Conjectures.Tfc.Tf052.Prior45TransferForms
import Conjectures.Tfc.Tf052.Prior45TransferAlgebra
noncomputable section
namespace TF45
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a ε : ℝ} {V : ℝ → ℝ} {f : Profile N} {T : N11.Op N} {u:N11.H N}

theorem rho_unit {w : ℝ→ℝ} (hw : N11.Wt N a w) (z : N11.H N) (hz : z≠0) :
    ∃ c : ℝ, 0<c ∧ massL2 (ρ w (c • z))=1 := by
  have hp := rho_pos (x:=z) hw hz
  refine ⟨_,inv_pos.mpr (Real.sqrt_pos.mpr hp),?_⟩
  rw [rho_scale,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem rho_unit_norm (hw : N11.Wt N a (fun r => 1/(1+a*V r))) (z : N11.H N)
    (hn : massL2 (ρ (fun r => 1/(1+a*V r)) z)=1) :
    1+a*(∫ y,V ‖y‖*(ρ (fun r => 1/(1+a*V r)) z y)^2)=‖z‖^2 := by
  have e := (formIdentity (V:=V) (rho_mem hw z) (rho_cost (V:=V) hw z) a).2
  rw [hn] at e
  exact e.symm.trans (rho_norm hw z)

theorem transferLow (hw : N11.Wt N a (fun r => 1/(1+a*V r)))
    (ht : N11.Acts a (fun r => 1/(1+a*V r)) T)
    (hu : ∀ z:N11.H N, inner ℝ u z = ∫ y,f y*ρ (fun r => 1/(1+a*V r)) z y)
    (low : ∀ h:Profile N, MemLp h 2 volume → massL2 h=1 →
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) → Integrable (fun x=>V ‖x‖*h x^2) volume →
      (∫ x,f x*h x)=0 → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) →
      pairEnergy (rieszKernel N a) h h ≤ (1+a*ε)*(1+a*∫ x,V ‖x‖*h x^2)) :
    ∀ z, inner ℝ u z=0 → inner ℝ z (T z) ≤ (1+a*ε)*‖z‖^2 := by
  apply lift_lower
  intro z hz hn
  obtain ⟨c,hc,he⟩ := rho_unit hw z hn
  let w := fun r => 1/(1+a*V r)
  let y := c • z
  have p : inner ℝ u y=0 := (real_inner_smul_right u z c).trans (by rw [hz,mul_zero])
  obtain ⟨hi,eq⟩ := rho_pair hw ht y y
  have e := low (ρ w y) (rho_mem hw y) he (rho_rad w y) (rho_cost (V:=V) hw y)
    ((hu y).symm.trans p) hi
  exact ⟨c,hc,eq.symm.trans_le (e.trans_eq (congrArg ((1+a*ε)*·) (rho_unit_norm (V:=V) hw y he)))⟩

end TF45
