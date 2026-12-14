import Conjectures.Tfc.Tf052.Prior45TransferLow
import Conjectures.Tfc.Tf052.Prior45TransferTest
noncomputable section
namespace TF45
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a ε δ : ℝ} {V : ℝ → ℝ} {T : N11.Op N} {f g : Profile N}

theorem transfer (hw : N11.Wt N a (fun r => 1/(1+a*V r)))
    (ht : N11.Acts a (fun r => 1/(1+a*V r)) T)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) (rg : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖)
    (fg : (∫ x,f x*g x)=0) (vf : Integrable (fun x=>V ‖x‖*f x^2) volume)
    (vg : Integrable (fun x=>V ‖x‖*g x^2) volume)
    (ep : 0<ε) (ae : a*ε<1) (de : ε<δ/8) (fw : (∫ x,f x^2/(1/(1+a*V ‖x‖)))≤2)
    (low : ∀ h:Profile N, MemLp h 2 volume → massL2 h=1 →
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) → Integrable (fun x=>V ‖x‖*h x^2) volume →
      (∫ x,f x*h x)=0 → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) →
      pairEnergy (rieszKernel N a) h h ≤ (1+a*ε)*(1+a*∫ x,V ‖x‖*h x^2))
    (test : ∀ u v:ℝ, let h := fun x=>u*f x+v*g x;
      (1-a*ε)*(∫ x,h x^2/(1/(1+a*V ‖x‖))) ≤ pairEnergy (rieszKernel N a) h h)
    (top : (1+a*ε)*(∫ x,f x^2/(1/(1+a*V ‖x‖)))+a*δ≤pairEnergy (rieszKernel N a) f f) :
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) ∧ Integrable (fun x=>V ‖x‖*h x^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
      (1-a*ε)*(1+a*∫ x,V ‖x‖*h x^2) ≤ pairEnergy (rieszKernel N a) h h ∧
      δ*(∫ x,f x*h x)^2 ≤ 8*ε*(1+a*∫ x,V ‖x‖*h x^2) := by
  let w := fun r => 1/(1+a*V r)
  obtain ⟨x,hx⟩ := rho_onto (w:=w) hw hf.aestronglyMeasurable.aemeasurable rf
    (formIdentity (V:=V) hf vf a).1
  obtain ⟨y,hy⟩ := rho_onto (w:=w) hw hg.aestronglyMeasurable.aemeasurable rg
    (formIdentity (V:=V) hg vg a).1
  obtain ⟨u,hu⟩ := normal (w:=w) hw hf rf
  have hlo := transferLow (u:=u) (V:=V) (f:=f) (ε:=ε) hw ht hu low
  have htest := transferTest (u:=u) (w:=w) (x:=x) (y:=y) (c:=1-a*ε)
    hw ht hu hx hy hg nf ng rg fg test
  obtain ⟨e1,e2⟩ := formPair (w:=w) hw ht x hx
  rw [e1] at fw
  rw [e1,e2] at top
  have gp := mul_pos hw.ap (show 0<δ by linarith)
  have st := lt_of_lt_of_le (lt_add_of_pos_right _ gp) top
  obtain ⟨l,cl,lb,_,z,hz,he,ho⟩ := second (w:=w) hw ht (sub_pos.mpr ae) htest ⟨u,hlo⟩ ⟨x,st⟩
  obtain ⟨b,hb,hbo,hbm⟩ := normalized (w:=w) (x:=z) (T:=T) hw hz he ho
  obtain ⟨pi,qe⟩ := rho_pair (w:=w) hw ht b b
  have norm := rho_unit_norm (V:=V) hw b hbm
  refine ⟨ρ w b,rho_mem hw b,hbm,rho_one (x:=b) hw hbo,rho_rad w b,rho_cost (V:=V) hw b,pi,?_,?_⟩
  · rw [norm,qe,hb]
    exact (mul_le_mul_of_nonneg_right cl (sq_nonneg _)).trans_eq
      ((congrArg (l*·) (real_inner_self_eq_norm_sq b).symm).trans (real_inner_smul_right b b l).symm)
  rw [norm,←hu]
  exact overlap (u:=u) (x:=b) (y:=x) hw.ap ep de ht.sym hb cl lb
    (normal_self (w:=w) hu hx nf) fw hlo top
end TF45
