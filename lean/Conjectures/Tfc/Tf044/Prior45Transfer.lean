import Conjectures.Tfc.Tf044.Prior45TransferForms
import Conjectures.Tfc.Tf044.Prior45TransferAlgebra

-- Adapted from Goldbach Proofs Tf045.TransferLow (Apache-2.0).
section Prior45TransferLow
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
end
end Prior45TransferLow

-- Adapted from Goldbach Proofs Tf045.TransferTest (Apache-2.0).
section Prior45TransferTest
noncomputable section
namespace TF45
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a c : ℝ} {w : ℝ → ℝ} {f g : Profile N} {T : N11.Op N} {u x y:N11.H N}

theorem transferTest (hw : N11.Wt N a w) (ht : N11.Acts a w T)
    (hu : ∀ z:N11.H N, inner ℝ u z = ∫ s,f s*ρ w z s)
    (hx : ρ w x =ᵐ[volume] f) (hy : ρ w y =ᵐ[volume] g)
    (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rg : ∃ F:ℝ→ℝ,∀ᵐ s ∂volume,g s=F ‖s‖)
    (fg : (∫ s,f s*g s)=0)
    (test : ∀ b d:ℝ, let h := fun s=>b*f s+d*g s;
      c*(∫ s,h s^2/w ‖s‖) ≤ pairEnergy (rieszKernel N a) h h) :
    ∀ v:N11.H N, ∃ z:N11.H N,z≠0 ∧ inner ℝ v z=0 ∧ c*‖z‖^2 ≤ inner ℝ z (T z) := by
  obtain ⟨v,hv⟩ := normal hw hg rg
  have ux := normal_self hu hx nf
  have uy := (normal_eq hu hy).trans fg
  have vx : inner ℝ v x=0 := by
    rw [normal_eq hv hx]
    simpa only [mul_comm] using fg
  have vy := normal_self hv hy ng
  apply test_two x y
  intro b d hn
  refine ⟨test_ind ux uy vx vy b d hn,?_⟩
  have h : ρ w (b • x + d • y) =ᵐ[volume] fun s=>b*f s+d*g s := by
    filter_upwards [rho_lin w x y b d,hx,hy] with z hz ex ey
    rw [hz,ex,ey]
  obtain ⟨eq,ep⟩ := formPair hw ht (b • x+d • y) h
  rw [←eq,←ep]
  exact test b d
end TF45
end
end Prior45TransferTest

-- Adapted from Goldbach Proofs Tf045.Transfer (Apache-2.0).
section Prior45Transfer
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
end
end Prior45Transfer
