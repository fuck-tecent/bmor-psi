import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSplitNormal
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterEvaluation

namespace SelectionLeinster
namespace CentralExtension

variable {V Y H : Type*} [AddCommGroup V] [AddCommGroup Y]
    [Module (ZMod 2) V] [Module (ZMod 2) Y] [Group H]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] Y)
    (ρ : H →* V ≃ₗ[ZMod 2] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)

def constructionKernelEquiv : (constructionVectorProjection β ρ hρ).ker ≃ Y where
  toFun x := x.1.left.central
  invFun z := ⟨centralLift β ρ hρ z,rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hv : x.1.left.vector = 0 := congrArg (fun a => a.left.toAdd) x.2
    have hg : x.1.right = 1 := congrArg SemidirectProduct.right x.2
    apply SemidirectProduct.ext
    · apply ext
      · exact hv.symm
      · rfl
    · exact hg.symm
  right_inv z := rfl

lemma card_constructionKernel :
    Nat.card (constructionVectorProjection β ρ hρ).ker = Nat.card Y :=
  Nat.card_congr (constructionKernelEquiv β ρ hρ)

lemma split_sup_kernel (W : Submodule (ZMod 2) V) (Z : Submodule (ZMod 2) Y)
    (hβ : ∀ v ∈ W, ∀ w : V, β v w ∈ Z) :
    splitSubgroup β ρ hρ W Z hβ ⊔ (constructionVectorProjection β ρ hρ).ker =
      splitSubgroup β ρ hρ W ⊤ (by intro v hv w; exact Submodule.mem_top) := by
  apply le_antisymm
  · apply sup_le
    · intro x hx
      exact ⟨hx.1,hx.2.1,Submodule.mem_top⟩
    · intro x hx
      have hv : x.left.vector = 0 := congrArg (fun a => a.left.toAdd) hx
      have hg : x.right = 1 := congrArg SemidirectProduct.right hx
      exact ⟨hg,hv ▸ W.zero_mem,Submodule.mem_top⟩
  · intro x hx
    have hp : pure β ρ hρ x.left.vector ∈ splitSubgroup β ρ hρ W Z hβ :=
      ⟨rfl,hx.2.1,Z.zero_mem⟩
    have hz : centralLift β ρ hρ x.left.central ∈ (constructionVectorProjection β ρ hρ).ker := rfl
    have hm := (splitSubgroup β ρ hρ W Z hβ ⊔ (constructionVectorProjection β ρ hρ).ker).mul_mem
      ((show splitSubgroup β ρ hρ W Z hβ ≤ _ from le_sup_left) hp)
      ((show (constructionVectorProjection β ρ hρ).ker ≤ _ from le_sup_right) hz)
    rw [pure_mul_central] at hm
    have he : (⟨⟨x.left.vector,x.left.central⟩,1⟩ : CGroup β ρ hρ) = x := by
      apply SemidirectProduct.ext
      · apply ext <;> rfl
      · exact hx.1.symm
    rwa [he] at hm

theorem card_split_image_quotient [Fintype Y]
    (W : Submodule (ZMod 2) V) (Z : Submodule (ZMod 2) Y)
    (hβ : ∀ v ∈ W, ∀ w : V, β v w ∈ Z) :
    Nat.card ((splitSubgroup β ρ hρ W Z hβ ⊔ (constructionVectorProjection β ρ hρ).ker).map
      (QuotientGroup.mk' (constructionVectorProjection β ρ hρ).ker)) = Nat.card W := by
  have h := card_sup_eq_kernel_mul_quotient (splitSubgroup β ρ hρ W Z hβ)
    (constructionVectorProjection β ρ hρ).ker
  rw [split_sup_kernel] at h
  have hc := card_splitSubgroup β ρ hρ W ⊤ (by intro v hv w; exact Submodule.mem_top)
  rw [hc,card_constructionKernel] at h
  have ht : Nat.card (⊤ : Submodule (ZMod 2) Y) = Nat.card Y :=
    Nat.card_congr (Equiv.Set.univ Y)
  rw [ht,mul_comm] at h
  have hY : 0 < Nat.card Y := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨0⟩
  rw [split_sup_kernel]
  exact Nat.eq_of_mul_eq_mul_left hY h.symm

end CentralExtension
end SelectionLeinster
