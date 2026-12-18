import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSplitWeight
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace SelectionLeinster
namespace CentralExtension

variable {V Y H : Type*} [AddCommGroup V] [AddCommGroup Y]
    [Module (ZMod 2) V] [Module (ZMod 2) Y] [Group H]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] Y)
    (ρ : H →* V ≃ₗ[ZMod 2] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)

def normalKernelIntersectionEquiv (N : Subgroup (CGroup β ρ hρ)) :
    (N ⊓ (constructionVectorProjection β ρ hρ).ker :) ≃ normalCentral β ρ hρ N where
  toFun x := ⟨x.1.left.central,by
    have hv : x.1.left.vector=0 := congrArg (fun a => a.left.toAdd) x.2.2
    have hg : x.1.right=1 := congrArg SemidirectProduct.right x.2.2
    have he : centralLift β ρ hρ x.1.left.central=x.1 := by
      apply SemidirectProduct.ext
      · apply ext
        · exact hv.symm
        · rfl
      · exact hg.symm
    change centralLift β ρ hρ x.1.left.central ∈ N
    rw [he]
    exact x.2.1⟩
  invFun z := ⟨centralLift β ρ hρ z.1,z.2,rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hv : x.1.left.vector=0 := congrArg (fun a => a.left.toAdd) x.2.2
    have hg : x.1.right=1 := congrArg SemidirectProduct.right x.2.2
    apply SemidirectProduct.ext
    · apply ext
      · exact hv.symm
      · rfl
    · exact hg.symm
  right_inv z := rfl

lemma card_image_center_mul_central (N : Subgroup (CGroup β ρ hρ)) [N.Normal] :
    Nat.card ((constructionVectorProjection β ρ hρ).ker.map (QuotientGroup.mk' N)) *
      Nat.card (normalCentral β ρ hρ N) = Nat.card Y := by
  have h := Subgroup.relIndex_mul_card N (constructionVectorProjection β ρ hρ).ker
  rw [← QuotientGroup.ker_mk' N,Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at h
  rw [Nat.card_congr (normalKernelIntersectionEquiv β ρ hρ N),card_constructionKernel] at h
  exact h

theorem card_image_center_eq_pow [Fintype Y] [FiniteDimensional (ZMod 2) Y]
    (N : Subgroup (CGroup β ρ hρ)) [N.Normal] :
    Nat.card ((constructionVectorProjection β ρ hρ).ker.map (QuotientGroup.mk' N)) =
      2^(Module.finrank (ZMod 2) (normalCentral β ρ hρ N).dualAnnihilator) := by
  classical
  let Z := normalCentral β ρ hρ N
  letI : Fintype Z := Fintype.ofFinite _
  have hZ : Nat.card Z=2^(Module.finrank (ZMod 2) Z) := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2) (V := Z)]
    simp
  have hY : Nat.card Y=2^(Module.finrank (ZMod 2) Y) := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2) (V := Y)]
    simp
  have h := card_image_center_mul_central β ρ hρ N
  change Nat.card ((constructionVectorProjection β ρ hρ).ker.map (QuotientGroup.mk' N)) * Nat.card Z = _ at h
  rw [hZ,hY,← Subspace.finrank_add_finrank_dualAnnihilator_eq Z,pow_add,mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

theorem kernel_square_eq_one (k : CGroup β ρ hρ)
    (hk : k ∈ (constructionVectorProjection β ρ hρ).ker) : k^2=1 := by
  have hv : k.left.vector=0 := congrArg (fun a => a.left.toAdd) hk
  have hg : k.right=1 := congrArg SemidirectProduct.right hk
  have hz : k.left.central+k.left.central=0 := by
    rw [← two_smul (ZMod 2)]
    have h2 : (2 : ZMod 2)=0 := by decide +kernel
    rw [h2,zero_smul]
  rw [pow_two]
  apply SemidirectProduct.ext
  · apply ext
    · change k.left.vector + ρ k.right k.left.vector=0
      simp [hv]
    · change k.left.central+k.left.central+β k.left.vector (ρ k.right k.left.vector)=0
      simp [hv,hz]
  · simp [hg]

end CentralExtension
end SelectionLeinster
