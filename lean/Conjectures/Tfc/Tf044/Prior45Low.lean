import Conjectures.Tfc.Tf044.Prior45Compact
import Conjectures.Tfc.Tf044.Prior45Cost
import Conjectures.Tfc.Tf044.Prior45Upper

-- Adapted from Goldbach Proofs Tf045.Recover (Apache-2.0).
section Prior45Recover
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

variable {α l : ℕ → ℝ} {W h : ℕ → Profile N} {V : Profile N} {γ c L : ℝ}

structure Strong (h : ℕ → Profile N) (f : Profile N) : Prop where
  mem : MemLp f 2 volume
  unit : massL2 f=1
  lim : Tendsto (fun i => massL2 (h i-f)) atTop (𝓝 0)
  point : ∀ᵐ x ∂volume,Tendsto (fun i => h i x) atTop (𝓝 (f x))

theorem recover (hn : 1≤N) (hg : 0<γ) (hc : 0<c)
    (ha : Tendsto α atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 L))
    (hw : ∀ i, ∀ᵐ x ∂volume,c*(1+‖x‖)^γ ≤ W i x)
    (hv : ∀ᵐ x ∂volume,Tendsto (fun i => W i x) atTop (𝓝 (V x)))
    (ht : ∀ i, Test (α i) (l i) (W i) (h i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Profile N, Strong (h ∘ φ) f ∧
      FiniteNearForm f ∧ Integrable (fun x => V x*f x^2) volume ∧
      (∫ x,V x*f x^2) ≤ L+criticalForm f := by
  obtain ⟨B,ε,hb⟩ := testBounds hn hg hc ha hl hw ht
  obtain ⟨ψ,hψ,he⟩ := extraction_of_frequently_atTop hb.frequently
  have hi i := (weightedMoment hc (hw i) (ht i).hf (ht i).hi).1
  obtain ⟨χ,hχ,f,hf,hu,hs,hp⟩ := compactUnit hn hg ε (ha.comp hψ.tendsto_atTop)
    (h:=h ∘ ψ) (fun i => (ht (ψ i)).hf) (fun i => (ht (ψ i)).hu)
    (fun i => hi _) (fun i => (he i).1) (fun i => (he i).2)
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  refine ⟨φ,hφ,f,⟨hf,hu,hs,hp⟩,?_⟩
  refine upper (V:=W ∘ φ) (f:=h ∘ φ) hn hg (ha.comp hφ.tendsto_atTop)
    (fun i => ⟨(ht (φ i)).hf,(ht (φ i)).hu⟩) hf hu hs (fun i => hi (φ i))
    (fun i => (he (χ i)).1) (fun i => ⟨(ht (φ i)).ha,(ht (φ i)).hn⟩)
    ?_ hp ?_ (fun i => (ht (φ i)).hi) (hl.comp hφ.tendsto_atTop)
    (fun i => (ht (φ i)).hz) (fun i => (ht (φ i)).ht)
  · filter_upwards [hv] with x hx using hx.comp hφ.tendsto_atTop
  · intro i
    filter_upwards [hw (φ i)] with x hx using le_trans (by positivity) hx
end TF45
end
end Prior45Recover

-- Adapted from Goldbach Proofs Tf045.CollisionOrth (Apache-2.0).
section Prior45CollisionOrth
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

theorem strongPair {h : Profile N} {d : ℕ→Profile N} (hf : MemLp f 2 volume)
    (hd : ∀ i,MemLp (d i) 2 volume) (hh : Strong d h) :
    Tendsto (fun i => ∫ x,f x*d i x) atTop (𝓝 (∫ x,f x*h x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh' := (hh.lim.const_mul (massL2 f)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hh'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh'
  rw [Real.norm_eq_abs,← integral_sub (f:=fun x=>f x*d i x) (g:=fun x=>f x*h x) (hf.integrable_mul (hd i)) (hf.integrable_mul hh.mem)]
  simp only [←mul_sub]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Weak.square_pair_bound hf ((hd i).sub hh.mem)

private lemma quad {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    (∫ x,(a*f x+b*g x)^2 ∂μ)=a^2*(∫ x,f x^2 ∂μ)+2*a*b*(∫ x,f x*g x ∂μ)+b^2*(∫ x,g x^2 ∂μ) := by
  have h1 := hf.integrable_sq.const_mul (a^2)
  have h2 : Integrable (fun x=>2*a*b*(f x*g x)) μ := (hf.integrable_mul hg).const_mul (2*a*b)
  have h3 := hg.integrable_sq.const_mul (b^2)
  have e : (fun x=>(a*f x+b*g x)^2) = fun x=>a^2*f x^2+2*a*b*(f x*g x)+b^2*g x^2 := by
    funext x
    ring
  rw [e,integral_add (f:=fun x=>a^2*f x^2+2*a*b*(f x*g x)) (h1.add h2) h3,
    integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul]

theorem massPoly (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a b : ℝ) :
    massL2 (fun x=>a*f x+b*g x) =
    a^2*massL2 f+2*a*b*(∫ x,f x*g x)+b^2*massL2 g := by
  simpa only [massL2,sq_abs,lebesgue] using quad hf hg a b

theorem collisionOrth {h : Profile N} {d : ℕ→Profile N} {t : ℕ→ℝ}
    (hf : MemLp f 2 volume) (hu : massL2 f=1) (hd : ∀ i, MemLp (d i) 2 volume)
    (hu' : ∀ i,massL2 (d i)=1) (ht : ∀ i,0<t i) (ht' : Tendsto t atTop (𝓝 0))
    (hg : ∀ i,massL2 (fun x=>f x-t i*d i x)=1) (hh : Strong d h) : (∫ x,f x*h x)=0 := by
  apply tendsto_nhds_unique (strongPair hf hd hh)
  have tl := ht'.div_const 2
  rw [zero_div] at tl
  apply tl.congr
  intro i
  have e := massPoly hf (hd i) 1 (-(t i))
  simp only [one_mul,neg_mul,←sub_eq_add_neg,hg,hu,hu'] at e
  apply mul_left_cancel₀ (ht i).ne'
  linarith
end TF45
end
end Prior45CollisionOrth

-- Adapted from Goldbach Proofs Tf045.Low (Apache-2.0).
section Prior45Low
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
end
end Prior45Low
