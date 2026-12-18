import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterExtension
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterProductNormal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped commutatorElement

namespace SelectionLeinster

variable {V H : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Group H]
    (ρ : H →* V ≃ₗ[ZMod 2] V)

abbrev VectorSemidirect := (Multiplicative V) ⋊[CentralExtension.vectorAction ρ] H

def vectorNormalSubmodule (N : Subgroup (VectorSemidirect ρ)) : Submodule (ZMod 2) V  := {
  carrier := {v | (SemidirectProduct.inl (Multiplicative.ofAdd v) : VectorSemidirect ρ) ∈ N}
  zero_mem' := N.one_mem, add_mem' {v w} hv hw := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd (v+w)) : VectorSemidirect ρ) ∈ N
    rw [ofAdd_add, map_mul]
    exact N.mul_mem hv hw
  smul_mem' c v hv := by
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide +kernel
    rcases hcases c with rfl | rfl
    · simpa using N.one_mem
    · simpa using hv

  }

lemma vectorNormalSubmodule_stable (N : Subgroup (VectorSemidirect ρ)) [N.Normal]
    (g : H) (v : V) (hv : v ∈ vectorNormalSubmodule ρ N) :
    ρ g v ∈ vectorNormalSubmodule ρ N := by
  change (SemidirectProduct.inl (CentralExtension.vectorAction ρ g (Multiplicative.ofAdd v)) :
    VectorSemidirect ρ) ∈ N
  rw [SemidirectProduct.inl_aut]
  simpa only [map_inv] using (inferInstance : N.Normal).conj_mem
    (SemidirectProduct.inl (Multiplicative.ofAdd v)) hv (SemidirectProduct.inr g)

lemma vectorSemidirect_commutator_inl (a : VectorSemidirect ρ) (v : V) :
    ⁅a, (SemidirectProduct.inl (Multiplicative.ofAdd v) : VectorSemidirect ρ)⁆ =
      (SemidirectProduct.inl (Multiplicative.ofAdd (ρ a.right v - v)) : VectorSemidirect ρ) := by
  rw [commutatorElement_def]
  apply SemidirectProduct.ext
  · change ((a * (SemidirectProduct.inl (Multiplicative.ofAdd v) : VectorSemidirect ρ) * a⁻¹ *
      (SemidirectProduct.inl (Multiplicative.ofAdd v) : VectorSemidirect ρ)⁻¹).left).toAdd =
        ρ a.right v - v
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, mul_one, mul_inv_cancel, inv_one, map_one,
      MulAut.one_apply]
    simp [CentralExtension.vectorAction, mul_apply_eq_comp, sub_eq_add_neg, div_eq_mul_inv] <;> abel
  · simp [commutatorElement_def, div_eq_mul_inv]

lemma vectorSemidirect_right_eq_one (a : VectorSemidirect ρ) (ha : a.right = 1) :
    a = SemidirectProduct.inl a.left := by
  apply SemidirectProduct.ext
  · rfl
  · exact ha

def NoFixedSubquotients : Prop :=
  ∀ (W : Submodule (ZMod 2) V),
    (∀ g : H, ∀ v ∈ W, ρ g v ∈ W) →
    ∀ v : V, (∀ g : H, ρ g v - v ∈ W) → v ∈ W

lemma full_projection_eq_top (hρ : NoFixedSubquotients ρ)
    (N : Subgroup (VectorSemidirect ρ)) [N.Normal]
    (hN : N.map SemidirectProduct.rightHom = ⊤) : N = ⊤ := by
  have hV : ∀ v : V, (SemidirectProduct.inl (Multiplicative.ofAdd v) : VectorSemidirect ρ) ∈ N := by
    intro v
    apply hρ (vectorNormalSubmodule ρ N) (vectorNormalSubmodule_stable ρ N) v
    intro g
    have hg : g ∈ N.map SemidirectProduct.rightHom := by rw [hN]; trivial
    obtain ⟨a, ha, hag⟩ := hg
    change a.right = g at hag
    have hcomm := Subgroup.commutator_le_left N ⊤
      (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top
        (SemidirectProduct.inl (Multiplicative.ofAdd v) : VectorSemidirect ρ)))
    rw [vectorSemidirect_commutator_inl, hag] at hcomm
    exact hcomm
  apply top_le_iff.mp
  intro x _
  have hg : x.right ∈ N.map SemidirectProduct.rightHom := by rw [hN]; trivial
  obtain ⟨a, ha, hag⟩ := hg
  have hax : (a⁻¹ * x).right = 1 := by simp [← hag]
  have hb : a⁻¹ * x ∈ N := by
    rw [vectorSemidirect_right_eq_one ρ _ hax]
    exact hV _
  simpa using N.mul_mem ha hb

theorem vectorSemidirect_normalCenterless [IsSimpleGroup H]
    (hZ : Subgroup.center H = ⊥) (hρ : NoFixedSubquotients ρ) :
    NormalCenterless (VectorSemidirect ρ) := by
  intro N _ x hx
  let K : Subgroup H := N.map SemidirectProduct.rightHom
  haveI : K.Normal := Subgroup.Normal.map inferInstance _ SemidirectProduct.rightHom_surjective
  rcases Subgroup.Normal.eq_bot_or_eq_top K with hK | hK
  · have hxH : x.right ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
      have hcomm : ⁅x.right,g⁆ ∈ K := by
        refine ⟨⁅x, SemidirectProduct.inr g⁆, hx _, ?_⟩
        simp [map_commutatorElement]
      simpa [hK] using hcomm
    have hright : x.right = 1 := by simpa [hZ] using hxH
    rw [vectorSemidirect_right_eq_one ρ x hright]
    apply hρ (vectorNormalSubmodule ρ N) (vectorNormalSubmodule_stable ρ N) x.left.toAdd
    intro g
    have hcomm := N.inv_mem (hx (SemidirectProduct.inr g))
    rw [commutatorElement_inv, vectorSemidirect_right_eq_one ρ x hright] at hcomm
    change ⁅(SemidirectProduct.inr g : VectorSemidirect ρ),
      (SemidirectProduct.inl (Multiplicative.ofAdd x.left.toAdd) : VectorSemidirect ρ)⁆ ∈ N at hcomm
    rw [vectorSemidirect_commutator_inl] at hcomm
    exact hcomm
  · have hN : N = ⊤ := full_projection_eq_top ρ hρ N hK
    rw [hN]
    trivial

def vectorSubgroup (W : Submodule (ZMod 2) V) : Subgroup (VectorSemidirect ρ) where
  carrier := {x | x.right = 1 ∧ x.left.toAdd ∈ W}
  one_mem' := ⟨rfl, W.zero_mem⟩
  mul_mem' {a b} ha hb := by
    constructor
    · simp [ha.1, hb.1]
    · change (a.left * (CentralExtension.vectorAction ρ a.right) b.left).toAdd ∈ W
      rw [ha.1, map_one, MulAut.one_apply]
      exact W.add_mem ha.2 hb.2
  inv_mem' {a} ha := by
    constructor
    · simp [ha.1]
    · change ((CentralExtension.vectorAction ρ a.right⁻¹) a.left⁻¹).toAdd ∈ W
      rw [ha.1, inv_one, map_one, MulAut.one_apply]
      exact W.neg_mem ha.2

theorem vectorSubgroup_normal (W : Submodule (ZMod 2) V)
    (hW : ∀ g : H, ∀ v ∈ W, ρ g v ∈ W) : (vectorSubgroup ρ W).Normal := by
  apply Subgroup.commutator_top_left_le_iff.mp
  apply Subgroup.commutator_le.mpr
  intro a _ b hb
  rw [vectorSemidirect_right_eq_one ρ b hb.1]
  change ⁅a, (SemidirectProduct.inl (Multiplicative.ofAdd b.left.toAdd) : VectorSemidirect ρ)⁆ ∈ _
  rw [vectorSemidirect_commutator_inl]
  exact ⟨rfl, W.sub_mem (hW _ _ hb.2) hb.2⟩

theorem normal_semidirect_classification [IsSimpleGroup H] (hρ : NoFixedSubquotients ρ)
    (N : Subgroup (VectorSemidirect ρ)) [N.Normal] :
    N = ⊤ ∨ N = vectorSubgroup ρ (vectorNormalSubmodule ρ N) := by
  let K : Subgroup H := N.map SemidirectProduct.rightHom
  haveI : K.Normal := Subgroup.Normal.map inferInstance _ SemidirectProduct.rightHom_surjective
  rcases Subgroup.Normal.eq_bot_or_eq_top K with hK | hK
  · right
    ext x
    constructor
    · intro hx
      have hxK : x.right ∈ K := Subgroup.mem_map_of_mem SemidirectProduct.rightHom hx
      have hright : x.right = 1 := by simpa [hK] using hxK
      constructor
      · exact hright
      · change (SemidirectProduct.inl x.left : VectorSemidirect ρ) ∈ N
        rwa [← vectorSemidirect_right_eq_one ρ x hright]
    · rintro ⟨hright, hx⟩
      rw [vectorSemidirect_right_eq_one ρ x hright]
      exact hx
  · left
    exact full_projection_eq_top ρ hρ N hK

def vectorSubgroupEquiv (W : Submodule (ZMod 2) V) : vectorSubgroup ρ W ≃ W where
  toFun x := ⟨x.1.left.toAdd, x.2.2⟩
  invFun v := ⟨SemidirectProduct.inl (Multiplicative.ofAdd v.1), rfl, v.2⟩
  left_inv x := by
    apply Subtype.ext
    exact (vectorSemidirect_right_eq_one ρ x.1 x.2.1).symm
  right_inv v := rfl

theorem card_vectorSubgroup (W : Submodule (ZMod 2) V) :
    Nat.card (vectorSubgroup ρ W) = Nat.card W := Nat.card_congr (vectorSubgroupEquiv ρ W)

end SelectionLeinster
