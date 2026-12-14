import Conjectures.Tfc.Tf044.Prior45Low
import Conjectures.Tfc.Tf044.Prior45Cost
import Conjectures.Tfc.Tf044.Prior45TransferForms
import Conjectures.Tfc.Tf044.Prior45Transfer

-- Adapted from Goldbach Proofs Tf045.TransferLimit (Apache-2.0).
section Prior45TransferLimit
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
variable {N : ℕ} {γ c C δ : ℝ} {α ε : ℕ→ℝ} {V : ℕ→ℝ→ℝ}
  {W f : Profile N} {h : ℕ→Profile N}

theorem oneStrong (ho : ∀ i, One (h i)) (hs : Strong h f) : One f := by
  choose S hS hO using ho
  refine ⟨{x | (∀ i,x∈S i) ∧ Tendsto (fun i => h i x) atTop (𝓝 (f x))},
    (ae_all_iff.mpr hS).and hs.point,?_⟩
  intro x hx y hy lt hfx hfy
  obtain ⟨i,hx',hy'⟩ :=
    ((hx.2.eventually (gt_mem_nhds hfx)).and (hy.2.eventually (lt_mem_nhds hfy))).exists
  exact hO i _ (hx.1 i) _ (hy.1 i) lt hx' hy'

private theorem shift_int {g P : Profile N} (hm : MemLp g 2 volume)
    (hn : massL2 g=1) (hi : Integrable (fun x => P x*g x^2) volume) (B C : ℝ) :
    Integrable (fun x => B*(P x+C)*g x^2) volume ∧
    (∫ x, B*(P x+C)*g x^2)=B*((∫ x,P x*g x^2)+C) := by
  have eq (x : Space N) : B*(P x+C)*g x^2=B*(P x*g x^2+C*g x^2) := by ring
  simp only [massL2,lebesgue,sq_abs] at hn
  simp only [eq]
  refine ⟨(hi.add (hm.integrable_sq.const_mul C)).const_mul B,?_⟩
  rw [integral_const_mul,integral_add hi (hm.integrable_sq.const_mul C),integral_const_mul,hn,mul_one]

private theorem step_test {g P : Profile N} {a e : ℝ} (ha : 0<a) (hu : a<N)
    (hm : MemLp g 2 volume) (hn : massL2 g=1) (hi : Integrable (fun x=>P x*g x^2) volume)
    (hz : Integrable (pairIntegrand (rieszKernel N a) g g) (volume.prod volume))
    (hD : (1-a*e)*(1+a*∫ x,P x*g x^2) ≤ pairEnergy (rieszKernel N a) g g) (C : ℝ) :
    Test a (e+(1-a*e)*C) (fun x => (1-a*e)*(P x+C)) g := by
  obtain ⟨i,q⟩ := shift_int hm hn hi (1-a*e) C
  refine ⟨ha.le,hu,hm,hn,i,fun h => (ha.ne' h).elim,fun _ => ⟨hz,?_⟩⟩
  rw [hn,q,← sub_le_iff_le_add',le_div_iff₀ ha]
  linear_combination hD

theorem transferLimit (hn : 1≤N) (hg : 0<γ) (hc : 0<c) (hd : 0<δ)
    (hf : MemLp f 2 volume) (ha : Tendsto α atTop (𝓝 0)) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ i,0<α i ∧ α i<N ∧ 0<ε i ∧ α i*ε i<1/2)
    (hv : ∀ i,∀ᵐ x:Space N ∂volume,c*(1+‖x‖)^γ-C ≤ V i ‖x‖)
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i => V i ‖x‖) atTop (𝓝 (W x)))
    (ht : ∀ i, MemLp (h i) 2 volume ∧ massL2 (h i)=1 ∧ One (h i) ∧
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h i x=F ‖x‖) ∧ Integrable (fun x=>V i ‖x‖*h i x^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N (α i)) (h i) (h i)) (volume.prod volume) ∧
      (1-α i*ε i)*(1+α i*∫ x,V i ‖x‖*h i x^2) ≤ pairEnergy (rieszKernel N (α i)) (h i) (h i) ∧
      δ*(∫ x,f x*h i x)^2 ≤ 8*ε i*(1+α i*∫ x,V i ‖x‖*h i x^2)) :
    ∃ g:Profile N, MemLp g 2 volume ∧ massL2 g=1 ∧ One g ∧ (∫ x,f x*g x)=0 ∧
      FiniteNearForm g ∧ Integrable (fun x=>W x*g x^2) volume ∧ (∫ x,W x*g x^2) ≤ criticalForm g := by
  let A := fun i (x:Space N) => (1-α i*ε i)*(V i ‖x‖+C)
  let l := fun i => ε i+(1-α i*ε i)*C
  have tl : Tendsto l atTop (𝓝 C) := by
    simpa only [zero_mul,sub_zero,one_mul,zero_add] using
      he.add (((ha.mul he).const_sub 1).mul_const C)
  have wa : ∀ i,∀ᵐ x ∂volume,c/2*(1+‖x‖)^γ ≤ A i x := by
    intro i
    filter_upwards [hv i] with x hx
    dsimp only [A]
    rw [show c/2*(1+‖x‖)^γ = (1/2)*(c*(1+‖x‖)^γ) by ring]
    apply mul_le_mul (by linarith [(hp i).2.2.2]) (by linarith) (by positivity)
    linarith [(hp i).2.2.2]
  have ta : ∀ᵐ x ∂volume,Tendsto (fun i => A i x) atTop (𝓝 (W x+C)) := by
    filter_upwards [hw] with x hx
    simpa only [zero_mul,sub_zero,one_mul] using ((ha.mul he).const_sub 1).mul (hx.add_const C)
  have step (i) : Test (α i) (l i) (A i) (h i) := by
    obtain ⟨hm,hu,_,_,hi,hz,hD,_⟩ := ht i
    exact step_test (P:=fun x=>V i ‖x‖) (hp i).1 (hp i).2.1 hm hu hi hz hD C
  obtain ⟨φ,hφ,g,hs,fn,hi,hq⟩ := recover (V:=fun x=>W x+C) hn hg (half_pos hc) ha tl wa ta step
  refine ⟨g,hs.mem,hs.unit,oneStrong (fun i => (ht (φ i)).2.2.1) hs,?_,fn,?_⟩
  · obtain ⟨B,hB,hb⟩ := testCost hn hg (half_pos hc) ha tl wa step
    have lim := strongPair (d:=h ∘ φ) hf (fun i => (ht (φ i)).1) hs
    have li := (lim.pow 2).const_mul δ
    have ri := ((he.const_mul 8).mul ((ha.mul_const (2*B-C)).const_add 1)).comp hφ.tendsto_atTop
    have e : δ*(∫ x,f x*g x)^2 ≤ 8*0*(1+0*(2*B-C)) := by
      apply le_of_tendsto_of_tendsto li ri
      filter_upwards [hφ.tendsto_atTop.eventually hb] with i hi'
      let j := φ i
      obtain ⟨hm,hu,_,_,hv',_,_,bound⟩ := ht j
      obtain ⟨pa,_,pe,hh⟩ := hp j
      have e := (shift_int (P:=fun x=>V j ‖x‖) hm hu hv' (1-α j*ε j) C).2
      have u : (∫ x,V j ‖x‖*h j x^2) ≤ 2*B-C := by
        apply le_sub_iff_add_le.mpr
        apply le_of_mul_le_mul_left _ (show 0<1-α j*ε j by linarith)
        exact (e.symm.trans_le hi').trans (by nlinarith [mul_lt_mul_of_pos_right hh hB])
      exact bound.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left u pa.le) _) (by positivity))
    by_contra hh
    linarith [mul_pos hd (sq_pos_of_ne_zero hh)]
  · have hw' : Integrable (fun x=>W x*g x^2) volume := by
      refine (hi.sub (hs.mem.integrable_sq.const_mul C)).congr ?_
      filter_upwards with x
      change (W x+C)*g x^2-C*g x^2=_
      ring
    refine ⟨hw',?_⟩
    have e := (shift_int hs.mem hs.unit hw' 1 C).2
    simp only [one_mul] at e
    rw [e] at hq
    linarith
end TF45
end
end Prior45TransferLimit

-- Adapted from Goldbach Proofs Tf045.Gap (Apache-2.0).
section Prior45Gap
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
end
end Prior45Gap
