import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterExtension
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSemidirectNormal

namespace SelectionLeinster

open scoped commutatorElement

namespace CentralExtension

variable {V Y H : Type*} [AddCommGroup V] [AddCommGroup Y]
    [Module (ZMod 2) V] [Module (ZMod 2) Y] [Group H]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] Y)
    (ρ : H →* V ≃ₗ[ZMod 2] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)

abbrev CGroup := construction β ρ hρ

def pure (v : V) : CGroup β ρ hρ := ⟨⟨v, 0⟩, 1⟩

def centralLift (z : Y) : CGroup β ρ hρ :=
  constructionCenterEmbedding β ρ hρ (Multiplicative.ofAdd z)

@[simp] lemma pure_vector (v : V) : (pure β ρ hρ v).left.vector = v := rfl
@[simp] lemma pure_central (v : V) : (pure β ρ hρ v).left.central = 0 := rfl
@[simp] lemma pure_right (v : V) : (pure β ρ hρ v).right = 1 := rfl
@[simp] lemma central_vector (z : Y) : (centralLift β ρ hρ z).left.vector = 0 := rfl
@[simp] lemma central_central (z : Y) : (centralLift β ρ hρ z).left.central = z := rfl
@[simp] lemma central_right (z : Y) : (centralLift β ρ hρ z).right = 1 := rfl

def normalCentral (N : Subgroup (CGroup β ρ hρ)) : Submodule (ZMod 2) Y  := {
  carrier := {z | centralLift β ρ hρ z ∈ N}
  zero_mem' := N.one_mem, add_mem' {z w} hz hw := by
    change constructionCenterEmbedding β ρ hρ (Multiplicative.ofAdd (z+w)) ∈ N
    rw [ofAdd_add, map_mul]
    exact N.mul_mem hz hw
  smul_mem' c z hz := by
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide +kernel
    rcases hcases c with rfl | rfl
    · simpa [centralLift] using N.one_mem
    · simpa using hz

  }

@[simp] lemma pure_zero : pure β ρ hρ 0 = 1 := rfl

lemma pure_mul_central (v : V) (z : Y) :
    pure β ρ hρ v * centralLift β ρ hρ z = ⟨⟨v,z⟩,1⟩ := by
  apply SemidirectProduct.ext
  · apply ext <;> simp [pure, centralLift, constructionCenterEmbedding, centerEmbedding]
  · simp

lemma pure_add_formula (v w : V) :
    pure β ρ hρ (v+w) =
      (pure β ρ hρ v * pure β ρ hρ w) * centralLift β ρ hρ (-β v w) := by
  apply SemidirectProduct.ext
  · apply ext <;> simp [pure, centralLift, constructionCenterEmbedding, centerEmbedding]
  · simp

lemma pure_neg_formula (v : V) :
    pure β ρ hρ (-v) =
      (pure β ρ hρ v)⁻¹ * centralLift β ρ hρ (-β v v) := by
  apply SemidirectProduct.ext
  · apply ext <;> simp [pure, centralLift, constructionCenterEmbedding, centerEmbedding]
  · simp

def normalPure (N : Subgroup (CGroup β ρ hρ))
    (hβ : ∀ x ∈ N, ∀ w : V, β x.left.vector w ∈ normalCentral β ρ hρ N) :
    Submodule (ZMod 2) V  := {
  carrier := {v | pure β ρ hρ v ∈ N}
  zero_mem' := N.one_mem, add_mem' {v w} hv hw := by
    change pure β ρ hρ (v+w) ∈ N
    rw [pure_add_formula]
    exact N.mul_mem (N.mul_mem hv hw) ((normalCentral β ρ hρ N).neg_mem (hβ _ hv w))
  smul_mem' c v hv := by
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide +kernel
    rcases hcases c with rfl | rfl
    · simpa [pure_zero] using N.one_mem
    · simpa using hv

  }

lemma pure_conjugate (g : H) (v : V) :
    pure β ρ hρ (ρ g v) =
      SemidirectProduct.inr g * pure β ρ hρ v * SemidirectProduct.inr g⁻¹ := by
  exact SemidirectProduct.inl_aut g (⟨v,0⟩ : CentralExtension β)

lemma normalPure_stable (N : Subgroup (CGroup β ρ hρ)) [N.Normal]
    (hβ : ∀ x ∈ N, ∀ w : V, β x.left.vector w ∈ normalCentral β ρ hρ N)
    (g : H) (v : V) (hv : v ∈ normalPure β ρ hρ N hβ) :
    ρ g v ∈ normalPure β ρ hρ N hβ := by
  change pure β ρ hρ (ρ g v) ∈ N
  rw [pure_conjugate]
  simpa only [map_inv] using (inferInstance : N.Normal).conj_mem
    (pure β ρ hρ v) hv (SemidirectProduct.inr g)

lemma right_one (x : CGroup β ρ hρ) (hx : x.right = 1) :
    x = SemidirectProduct.inl x.left := by
  apply SemidirectProduct.ext
  · rfl
  · exact hx

lemma conjugate_difference_formula (g : H) (x : CentralExtension β) :
    (SemidirectProduct.inr g * SemidirectProduct.inl x * SemidirectProduct.inr g⁻¹) *
      (SemidirectProduct.inl x⁻¹ : CGroup β ρ hρ) =
        pure β ρ hρ (ρ g x.vector - x.vector) *
          centralLift β ρ hρ (β x.vector x.vector - β (ρ g x.vector) x.vector) := by
  rw [← SemidirectProduct.inl_aut, ← map_mul, pure_mul_central]
  apply SemidirectProduct.ext
  · apply ext
    · change ρ g x.vector + -x.vector = ρ g x.vector - x.vector
      exact (sub_eq_add_neg _ _).symm
    · change x.central + (-x.central + β x.vector x.vector) +
        β (ρ g x.vector) (-x.vector) = β x.vector x.vector - β (ρ g x.vector) x.vector
      simp only [map_neg]
      abel
  · rfl

lemma pure_vector_mem_of_normal (N : Subgroup (CGroup β ρ hρ)) [N.Normal]
    (hβ : ∀ x ∈ N, ∀ w : V, β x.left.vector w ∈ normalCentral β ρ hρ N)
    (hNF : NoFixedSubquotients ρ)
    (x : CGroup β ρ hρ) (hx : x ∈ N) (hr : x.right = 1) :
    pure β ρ hρ x.left.vector ∈ N := by
  apply hNF (normalPure β ρ hρ N hβ) (normalPure_stable β ρ hρ N hβ) x.left.vector
  intro g
  have hconj := (inferInstance : N.Normal).conj_mem x hx (SemidirectProduct.inr g)
  have hd := N.mul_mem hconj (N.inv_mem hx)
  rw [right_one β ρ hρ x hr] at hd
  simp only [← map_inv] at hd
  rw [conjugate_difference_formula] at hd
  have hvg : β (ρ g x.left.vector) x.left.vector ∈ normalCentral β ρ hρ N := by
    have hc := hconj
    rw [right_one β ρ hρ x hr] at hc
    simp only [← map_inv, ← SemidirectProduct.inl_aut] at hc
    exact hβ _ hc x.left.vector
  have hz := (normalCentral β ρ hρ N).sub_mem (hβ _ hx x.left.vector) hvg
  change pure β ρ hρ (ρ g x.left.vector - x.left.vector) ∈ N
  exact (N.mul_mem_cancel_right (show centralLift β ρ hρ
    (β x.left.vector x.left.vector - β (ρ g x.left.vector) x.left.vector) ∈ N from hz)).mp hd

theorem normal_extension_classification (N : Subgroup (CGroup β ρ hρ)) [N.Normal]
    (hβ : ∀ x ∈ N, ∀ w : V, β x.left.vector w ∈ normalCentral β ρ hρ N)
    (hNF : NoFixedSubquotients ρ) (hNP : ∀ x ∈ N, x.right = 1)
    (x : CGroup β ρ hρ) :
    x ∈ N ↔ x.right = 1 ∧ x.left.vector ∈ normalPure β ρ hρ N hβ ∧
      x.left.central ∈ normalCentral β ρ hρ N := by
  constructor
  · intro hx
    have hr := hNP x hx
    have hv := pure_vector_mem_of_normal β ρ hρ N hβ hNF x hx hr
    refine ⟨hr,hv,?_⟩
    have hmul : pure β ρ hρ x.left.vector * centralLift β ρ hρ x.left.central = x := by
      rw [pure_mul_central]
      apply SemidirectProduct.ext
      · apply ext <;> rfl
      · exact hr.symm
    change centralLift β ρ hρ x.left.central ∈ N
    apply (N.mul_mem_cancel_left hv).mp
    rwa [hmul]
  · rintro ⟨hr,hv,hz⟩
    have hmul := N.mul_mem hv hz
    rw [pure_mul_central] at hmul
    have heq : (⟨⟨x.left.vector,x.left.central⟩,1⟩ : CGroup β ρ hρ) = x := by
      apply SemidirectProduct.ext
      · apply ext <;> rfl
      · exact hr.symm
    rwa [heq] at hmul

end CentralExtension
end SelectionLeinster
