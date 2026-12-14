import Conjectures.Tfc.Tf052.Prior45Compact
import Conjectures.Tfc.Tf052.Prior45Coercive
import Conjectures.Tfc.Tf052.Prior45Upper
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
