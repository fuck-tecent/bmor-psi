import Conjectures.Goldbach.FctCube10.Jacobian
import Conjectures.Goldbach.FctCube10.CleanLocalFibre

open NumberField IsDedekindDomain
namespace FctCube10.PureCubic.Five
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {s : ℤ}

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem even_outside (e : AdjoinRoot (f s) ≃ₐ[K] L) :
    (μ e).range ≤ selmerGroupAbove (𝓞 K) (𝓞 L) L S235 2 := by
  apply SignedImage.transport_le
  refine Cube10Local.adjoin_even_outside (𝓞 K) (𝓞 L) (k := b s) e rfl (bZ s) ?_ S235 ?_
  · rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 K) K L, bZ_map]
  · intro v hv
    refine ⟨fun h => hv (.inr (.inr h)), ?_⟩
    intro h
    rcases bad_bZ s v h with h|h
    · exact hv (.inl h)
    · exact hv (.inr (.inl h))

end FctCube10.PureCubic.Five
