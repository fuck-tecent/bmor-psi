import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Conjectures.Tfc.Tf000.Definitions
open TfcTf000 Set Filter Topology
namespace CriticalScale
theorem field_subsequence {N : ℕ} (F : ℕ → Profile N)
    (he : Equicontinuous F) (hb : ∀ x, ∃ B : ℝ, ∀ n, |F n x|≤B) :
    ∃ (v : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoLocallyUniformly (F ∘ φ) v atTop := by
  let G (n : ℕ) : C(Space N,ℝ) := ⟨F n,he.continuous n⟩
  let S := range G
  have hE : Equicontinuous (fun g : S => (g.val : Space N → ℝ)) := by
    let j (g : S) := g.property.choose
    have h (g : S) : G (j g)=g.val := g.property.choose_spec
    convert he.comp j using 1
    funext g x
    exact (congrArg (fun f : C(Space N,ℝ) => f x) (h g)).symm
  haveI : T2Space (UniformOnFun (Space N) ℝ {K | IsCompact K}) := UniformOnFun.t2Space_of_covering (eq_univ_of_forall fun x => mem_sUnion.mpr ⟨{x},isCompact_singleton,mem_singleton x⟩)
  have hc : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F:=fun g : C(Space N,ℝ) => (g : Space N → ℝ))
      (𝔖:={K | IsCompact K}) (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · exact fun K _ => hE.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨B,hB⟩ := hb x
      refine ⟨Icc (-B) B,isCompact_Icc,?_⟩
      rintro g ⟨n,rfl⟩
      exact abs_le.mp (hB n)
  obtain ⟨v,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨v,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht⟩
end CriticalScale
