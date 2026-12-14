import Conjectures.Tfc.Tf052.Prior45TransferLimit
import Conjectures.Tfc.Tf052.Prior45Transfer
import Conjectures.Tfc.Tf052.Prior45Low
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

variable {α : ℕ→ℝ} {γ c C δ : ℝ} {V : ℕ→ℝ→ℝ} {W : Profile N}

def TrialAt (a ε δ : ℝ) (V : ℝ→ℝ) (f g : Profile N) : Prop :=
    Integrable (fun x=>V ‖x‖*f x^2) volume ∧ Integrable (fun x=>V ‖x‖*g x^2) volume ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖)))≤2 ∧
    (∀ u v:ℝ, let h := fun x=>u*f x+v*g x;
      (1-a*ε)*(∫ x,h x^2/(1/(1+a*V ‖x‖))) ≤ pairEnergy (rieszKernel N a) h h) ∧
    (1+a*ε)*(∫ x,f x^2/(1/(1+a*V ‖x‖)))+a*δ≤pairEnergy (rieszKernel N a) f f

def ModeAt (a ε δ : ℝ) (V : ℝ→ℝ) (f h : Profile N) : Prop :=
    MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
    (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) ∧ Integrable (fun x=>V ‖x‖*h x^2) volume ∧
    Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
    (1-a*ε)*(1+a*∫ x,V ‖x‖*h x^2) ≤ pairEnergy (rieszKernel N a) h h ∧
    δ*(∫ x,f x*h x)^2 ≤ 8*ε*(1+a*∫ x,V ‖x‖*h x^2)

def HasMode (f W : Profile N) : Prop :=
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧ (∫ x,f x*h x)=0 ∧
      FiniteNearForm h ∧ Integrable (fun x=>W x*h x^2) volume ∧
      (∫ x,W x*h x^2)≤criticalForm h

lemma toMode {a ε : ℝ} {v : ℝ→ℝ} (hw : N11.Wt N a (fun r =>1/(1+a*v r)))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) (rg : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖)
    (fg : (∫ x,f x*g x)=0) (ep : 0<ε) (ae : a*ε<1) (de : ε<δ/8)
    (hl : Below a ε v f) (ht : TrialAt a ε δ v f g) : ∃ h, ModeAt a ε δ v f h := by
  obtain ⟨T,hT⟩ := N11.compact hw
  exact transfer (N:=N) (a:=a) (V:=v) (T:=T) (ε:=ε) (δ:=δ) (f:=f) (g:=g)
    hw hT hf hg nf ng rf rg fg ht.1 ht.2.1 ep ae de ht.2.2.1 hl ht.2.2.2.1 ht.2.2.2.2

lemma gap (hn : 1≤N) (hy : 0<γ) (hc : 0<c) (hd : 0<δ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) (rg : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖)
    (fg : (∫ x,f x*g x)=0) (hnn : NonnegOn f W)
    (ha : Tendsto α atTop (𝓝 0)) (hp : ∀ i,0<α i)
    (hv : ∀ i,∀ᵐ x:Space N ∂volume,c*(1+‖x‖)^γ-C ≤ V i ‖x‖)
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i=>V i ‖x‖) atTop (𝓝 (W x)))
    (wt : ∀ᶠ i in atTop,N11.Wt N (α i) (fun r=>1/(1+α i*V i r)))
    (ht : ∀ ε : ℝ,0<ε → ε<δ/8 → ∀ᶠ i in atTop, TrialAt (α i) ε δ (V i) f g) :
    HasMode f W := by
  obtain ⟨ε,_,he,te⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ)<δ/8 by positivity)
  have aux (n : ℕ) : ∃ i, n ≤ i ∧ α i < N ∧ α i*ε n<1/2 ∧ ∃ h,ModeAt (α i) (ε n) δ (V i) f h := by
    have ep : 0<ε n := (he n).1
    have de : ε n<δ/8 := (he n).2
    obtain ⟨i,hi,hi',hl,hw',ht'⟩ := ((eventually_ge_atTop n).and
      (((ha.mul_const (ε n)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)*ε n<1/2))).and
      ((below hn hy hc hf hnn ha hp hv hw ep).and (wt.and (ht _ ep de))))).exists
    exact ⟨i,hi,hw'.alt.trans_le (min_le_right _ _),hi',
      toMode (a:=α i) (v:=V i) hw' hf hg nf ng rf rg fg ep (by linarith) de hl ht'⟩
  choose φ hφ hN hε h hh using aux
  have tφ := tendsto_atTop_mono hφ tendsto_id
  exact transferLimit (V:=V ∘ φ) (h:=h) hn hy hc hd hf (ha.comp tφ) te
    (fun i=>⟨hp _,hN i,(he i).1,hε i⟩) (fun i => hv (φ i))
    (hw.mono fun _ hx => hx.comp tφ) hh
end TF45
