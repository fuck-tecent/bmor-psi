import Conjectures.Tfc.Tf055.PackMakeRead
import Conjectures.Tfc.Tf055.PackEntropyChart
import Conjectures.Tfc.Tf055.SingleRelSeq

-- Conjectures.Tfc.Tf055.ReadSeq
section UnitConjecturesTfcTf055ReadSeq
open MeasureTheory TfcTf000 Tf051Proof Filter Topology
open scoped BoundedContinuousFunction
namespace TF55

theorem readSeq {N : ℕ} {p t : ℝ} {f : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hbad : ¬ ChartUnique p t f) :
    ∃ (u : ℕ → ℝ) (g : Bool → ℕ → Profile N)
      (ι : Type) (_ : TopologicalSpace ι) (_ : DiscreteTopology ι)
      (E : Readout N ι) (z : Bool → ℕ → ι →ᵇ ℝ) (A B : ι →ᵇ ℝ),
      (∀ i, 0 < u i) ∧ (∀ b i, Champion p (u i) (g b i)) ∧
      (∀ i, ¬ g false i =ᵐ[volume] g true i) ∧ GoodRead E ∧
      (∀ b i, ∀ᵐ x ∂volume, E (z b i) x=g b i x/f x-1) ∧
      (∀ᵐ x ∂volume, E A x=f x^(2-2/p)) ∧
      (∀ᵐ x ∂volume, E B x=f x^(2-2/p)*Real.log (f x)) ∧
      (∀ᵐ x ∂volume, ∃ a : ι, ∀ v, E v x=v a) ∧
      (∀ W : Bool × ℕ → Bundle ι, (∀ i, (W i).1.2.2=z i.1 i.2) →
        Faithful E (Submodule.span ℝ (Set.range W))) ∧
      (∀ b, Tendsto (fun i=>((u i-t,J (u i) (g b i)-J t f,z b i) : State ι)) atTop (𝓝 0)) ∧
      ∀ b, Tendsto (fun i=>entropy (g b i)-entropy f) atTop (𝓝 0) := by
  obtain ⟨u,g,tp,tu,hg,ne,td⟩ := badSeq hbad
  have hrel (b : Bool) := relSeq hn hp hu ht hf tp tu (hg b) (td b)
  obtain ⟨C,_,hb⟩ := relBound hn hp hu ht hf
  let D := fun (i : Bool × ℕ) (x : Space N) => g i.1 i.2 x/f x-1
  let F := fun x => f x^(2-2/p)
  let G := fun x => F x*Real.log (f x)
  obtain ⟨ι,top,disc,E,z,A,B,he,hz,ha,hb',hx,hw,hc⟩ := makeRead D F G
    (fun i => (hrel i.1).1 i.2)
    ⟨C,hb.mono fun _ h => h.1⟩ ⟨C,hb.mono fun _ h=>h.2⟩
  refine ⟨u,g,ι,top,disc,E,fun b i=>z (b,i),A,B,tp,hg,ne,he,fun b i=>hz (b,i),ha,hb',hx,hw,
    ?_,fun b=>(hrel b).2.2.2⟩
  intro b
  have tz : Tendsto (fun i=>z (b,i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(hrel b).2.1 _ (half_pos hε)] with i hi
    rw [dist_zero_right]
    exact (hc (b,i) _ (half_pos hε).le hi).trans_lt (half_lt_self hε)
  have tt : Tendsto (fun i=>u i-t) atTop (𝓝 0) := by simpa using tu.sub_const t
  exact tt.prodMk_nhds ((hrel b).2.2.1.prodMk_nhds tz)

end TF55
end UnitConjecturesTfcTf055ReadSeq
