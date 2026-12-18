import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterExtensionNormal

namespace SelectionLeinster
namespace CentralExtension

variable {V Y H : Type*} [AddCommGroup V] [AddCommGroup Y]
    [Module (ZMod 2) V] [Module (ZMod 2) Y] [Group H]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] Y)
    (ρ : H →* V ≃ₗ[ZMod 2] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)

lemma conjugate_inl (a : CGroup β ρ hρ) (b : CentralExtension β) :
    a * SemidirectProduct.inl b * a⁻¹ =
      SemidirectProduct.inl (a.left * (actionHom β ρ hρ a.right) b * a.left⁻¹) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.inv_left, mul_one]
    change (a.left * (actionHom β ρ hρ a.right) b) *
        (actionHom β ρ hρ a.right) ((actionHom β ρ hρ a.right⁻¹) a.left⁻¹) = _
    simp
  · simp

lemma conjugate_inl_vector (a : CGroup β ρ hρ) (b : CentralExtension β) :
    (a * SemidirectProduct.inl b * a⁻¹).left.vector = ρ a.right b.vector := by
  rw [conjugate_inl]
  change a.left.vector + ρ a.right b.vector + -a.left.vector = _
  abel

lemma conjugate_inl_central (a : CGroup β ρ hρ) (b : CentralExtension β) :
    (a * SemidirectProduct.inl b * a⁻¹).left.central =
      b.central + β a.left.vector (ρ a.right b.vector) -
        β (ρ a.right b.vector) a.left.vector := by
  rw [conjugate_inl]
  change (a.left.central + b.central + β a.left.vector (ρ a.right b.vector)) +
    (-a.left.central + β a.left.vector a.left.vector) +
      β (a.left.vector + ρ a.right b.vector) (-a.left.vector) = _
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  abel

def splitSubgroup (W : Submodule (ZMod 2) V) (Z : Submodule (ZMod 2) Y)
    (hβ : ∀ v ∈ W, ∀ w : V, β v w ∈ Z) : Subgroup (CGroup β ρ hρ) where
  carrier := {x | x.right = 1 ∧ x.left.vector ∈ W ∧ x.left.central ∈ Z}
  one_mem' := ⟨rfl,W.zero_mem,Z.zero_mem⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1,hb.1], ?_, ?_⟩
    · change a.left.vector + ρ a.right b.left.vector ∈ W
      rw [ha.1,map_one]
      exact W.add_mem ha.2.1 hb.2.1
    · change a.left.central + b.left.central + β a.left.vector (ρ a.right b.left.vector) ∈ Z
      rw [ha.1,map_one]
      exact Z.add_mem (Z.add_mem ha.2.2 hb.2.2) (hβ _ ha.2.1 _)
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_, ?_⟩
    · change ρ a.right⁻¹ (-a.left.vector) ∈ W
      rw [ha.1,inv_one,map_one]
      exact W.neg_mem ha.2.1
    · change -a.left.central + β a.left.vector a.left.vector ∈ Z
      exact Z.add_mem (Z.neg_mem ha.2.2) (hβ _ ha.2.1 _)

theorem splitSubgroup_normal (W : Submodule (ZMod 2) V) (Z : Submodule (ZMod 2) Y)
    (hβ : ∀ v ∈ W, ∀ w : V, β v w ∈ Z)
    (hβ' : ∀ v ∈ W, ∀ w : V, β w v ∈ Z)
    (hW : ∀ g : H, ∀ v ∈ W, ρ g v ∈ W) :
    (splitSubgroup β ρ hρ W Z hβ).Normal := by
  constructor
  intro b hb a
  have hvg := hW a.right b.left.vector hb.2.1
  rw [right_one β ρ hρ b hb.1]
  refine ⟨by simp, ?_, ?_⟩
  · rw [conjugate_inl_vector]
    exact hvg
  · rw [conjugate_inl_central]
    exact Z.sub_mem (Z.add_mem hb.2.2 (hβ' _ hvg _)) (hβ _ hvg _)

def splitSubgroupEquiv (W : Submodule (ZMod 2) V) (Z : Submodule (ZMod 2) Y)
    (hβ : ∀ v ∈ W, ∀ w : V, β v w ∈ Z) :
    splitSubgroup β ρ hρ W Z hβ ≃ W × Z where
  toFun x := (⟨x.1.left.vector,x.2.2.1⟩,⟨x.1.left.central,x.2.2.2⟩)
  invFun x := ⟨⟨⟨x.1.1,x.2.1⟩,1⟩,rfl,x.1.2,x.2.2⟩
  left_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply ext <;> rfl
    · exact x.2.1.symm
  right_inv x := rfl

theorem card_splitSubgroup (W : Submodule (ZMod 2) V) (Z : Submodule (ZMod 2) Y)
    (hβ : ∀ v ∈ W, ∀ w : V, β v w ∈ Z) :
    Nat.card (splitSubgroup β ρ hρ W Z hβ) = Nat.card W * Nat.card Z := by
  rw [Nat.card_congr (splitSubgroupEquiv β ρ hρ W Z hβ),Nat.card_prod]

theorem normal_eq_splitSubgroup (N : Subgroup (CGroup β ρ hρ)) [N.Normal]
    (hβ : ∀ x ∈ N, ∀ w : V, β x.left.vector w ∈ normalCentral β ρ hρ N)
    (hNF : NoFixedSubquotients ρ) (hNP : ∀ x ∈ N, x.right = 1) :
    N = splitSubgroup β ρ hρ (normalPure β ρ hρ N hβ) (normalCentral β ρ hρ N)
      (by intro v hv w; exact hβ _ hv w) := by
  ext x
  exact normal_extension_classification β ρ hρ N hβ hNF hNP x

end CentralExtension
end SelectionLeinster
