import Conjectures.Tfc.Tf052.Prior45CollisionOrth
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

def NonnegOn (f W : Profile N) : Prop :=
  ∀ h : Profile N, MemLp h 2 volume → massL2 h=1 → (∫ x,f x*h x)=0 →
    FiniteNearForm h → Integrable (fun x=>W x*h x^2) volume →
    criticalForm h ≤ ∫ x,W x*h x^2

def Below (a ε : ℝ) (V : ℝ→ℝ) (f : Profile N) : Prop :=
  ∀ h:Profile N, MemLp h 2 volume → massL2 h=1 →
    (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) → Integrable (fun x=>V ‖x‖*h x^2) volume →
    (∫ x,f x*h x)=0 → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) →
    pairEnergy (rieszKernel N a) h h ≤ (1+a*ε)*(1+a*∫ x,V ‖x‖*h x^2)

lemma shiftInt {W h : Profile N} (hh : MemLp h 2 volume) (hm : massL2 h=1)
    (hi : Integrable (fun x=>W x*h x^2) volume) (C : ℝ) :
    Integrable (fun x=>(W x+C)*h x^2) volume ∧
    (∫ x,(W x+C)*h x^2)=(∫ x,W x*h x^2)+C := by
  simp only [add_mul]
  refine ⟨hi.add (hh.integrable_sq.const_mul C),?_⟩
  rw [integral_add hi (hh.integrable_sq.const_mul C),integral_const_mul]
  simp only [massL2,sq_abs,lebesgue] at hm
  rw [hm,mul_one]

lemma below {W : Profile N} {γ c C ε : ℝ} {α : ℕ→ℝ} {V : ℕ→ℝ→ℝ}
    (hn : 1≤N) (hg : 0<γ) (hc : 0<c) (hf : MemLp f 2 volume) (hnn : NonnegOn f W)
    (ha : Tendsto α atTop (𝓝 0)) (hp : ∀ i,0<α i)
    (hv : ∀ i,∀ᵐ x:Space N ∂volume,c*(1+‖x‖)^γ-C ≤ V i ‖x‖)
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i=>V i ‖x‖) atTop (𝓝 (W x))) (he : 0<ε) :
    ∀ᶠ i in atTop, Below (α i) ε (V i) f := by
  by_contra h
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hb : ∀ᶠ i in atTop, α i<N ∧ α i*C<1/2 :=
    (ha.eventually (gt_mem_nhds hn')).and ((ha.mul_const C).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)*C<1/2)))
  obtain ⟨φ,hφ,hb'⟩ := extraction_of_frequently_atTop ((not_eventually.mp h).and_eventually hb)
  have hh (i) := (hb' i).1
  unfold Below at hh
  push Not at hh
  choose H hH hu _ hr ho hi hD using hh
  have ht (i) : Test (α (φ i)) (C-ε/2) (fun x => V (φ i) ‖x‖+C) (H i) := by
    have ha' := hp (φ i)
    have hz := shiftInt (W:=fun x=>V (φ i) ‖x‖) (hH i) (hu i) (hr i) C
    refine ⟨ha'.le,(hb' i).2.1,hH i,hu i,hz.1,fun h0 => (ha'.ne' h0).elim,
      fun _ => ⟨hi i,?_⟩⟩
    rw [hz.2,hu i]
    have hn0 : 0≤∫ x,(V (φ i) ‖x‖+C)*H i x^2 := by
      apply integral_nonneg_of_ae
      filter_upwards [hv (φ i)] with x hx
      exact mul_nonneg (by linarith [show 0<c*(1+‖x‖)^γ by positivity]) (sq_nonneg _)
    rw [hz.2] at hn0
    have h1 : 1/2 ≤ 1+α (φ i)*(∫ x,V (φ i) ‖x‖*H i x^2) := by
      nlinarith [(hb' i).2.2,mul_nonneg ha'.le hn0]
    rw [←sub_le_iff_le_add',le_div_iff₀ ha']
    nlinarith only [hD i,mul_le_mul_of_nonneg_left h1 (mul_pos ha' he).le]
  obtain ⟨ψ,_,u,hs,hnr,hI,hlim⟩ := recover hn hg hc (ha.comp hφ.tendsto_atTop)
    tendsto_const_nhds (fun i => by
      filter_upwards [hv (φ i)] with x hx using sub_le_iff_le_add.mp hx)
    (V:=fun x=>W x+C) (by filter_upwards [hw] with x hx using
      (hx.comp hφ.tendsto_atTop).add_const C) ht
  have hd : (∫ x,f x*u x)=0 := tendsto_nhds_unique
    (strongPair hf (fun i => hH (ψ i)) hs) (tendsto_const_nhds.congr (fun i => (ho (ψ i)).symm))
  have hI' : Integrable (fun x => W x*u x^2) volume := by
    refine (hI.sub (hs.mem.integrable_sq.const_mul C)).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply,add_mul,add_sub_cancel_right]
  rw [(shiftInt hs.mem hs.unit hI' C).2] at hlim
  linarith [hnn _ hs.mem hs.unit hd hnr hI']
end TF45
