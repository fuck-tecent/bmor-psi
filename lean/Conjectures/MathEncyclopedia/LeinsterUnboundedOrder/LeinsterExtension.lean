import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic

namespace SelectionLeinster

variable {F V Y : Type*} [CommRing F] [AddCommGroup V] [AddCommGroup Y]
    [Module F V] [Module F Y]

 
structure CentralExtension (β : V →ₗ[F] V →ₗ[F] Y) where
  vector : V
  central : Y

namespace CentralExtension

variable (β : V →ₗ[F] V →ₗ[F] Y)

 lemma ext {a b : CentralExtension β}
    (hv : a.vector = b.vector) (hz : a.central = b.central) : a = b := by
  cases a
  cases b
  simp_all

instance : Group (CentralExtension β) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.vector + b.vector, a.central + b.central + β a.vector b.vector⟩
  inv a := ⟨-a.vector, -a.central + β a.vector a.vector⟩
  mul_assoc a b c := by
    apply ext
    · exact add_assoc _ _ _
    · change (a.central + b.central + β a.vector b.vector) + c.central +
        β (a.vector + b.vector) c.vector = a.central +
        (b.central + c.central + β b.vector c.vector) + β a.vector (b.vector + c.vector)
      simp only [map_add, LinearMap.add_apply]
      abel
  one_mul a := by
    apply ext
    · change 0 + a.vector = a.vector
      simp
    · change 0 + a.central + β 0 a.vector = a.central
      simp
  mul_one a := by
    apply ext
    · change a.vector + 0 = a.vector
      simp
    · change a.central + 0 + β a.vector 0 = a.central
      simp
  inv_mul_cancel a := by
    apply ext
    · change -a.vector + a.vector = 0
      simp
    · change (-a.central + β a.vector a.vector) + a.central + β (-a.vector) a.vector = 0
      simp only [map_neg, LinearMap.neg_apply]
      abel

@[simp] lemma mul_vector (a b : CentralExtension β) :
    (a * b).vector = a.vector + b.vector := rfl
@[simp] lemma mul_central (a b : CentralExtension β) :
    (a * b).central = a.central + b.central + β a.vector b.vector := rfl
@[simp] lemma inv_vector (a : CentralExtension β) : (a⁻¹).vector = -a.vector := rfl
@[simp] lemma inv_central (a : CentralExtension β) :
    (a⁻¹).central = -a.central + β a.vector a.vector := rfl
@[simp] lemma one_vector : (1 : CentralExtension β).vector = 0 := rfl
@[simp] lemma one_central : (1 : CentralExtension β).central = 0 := rfl

def equivProd : CentralExtension β ≃ V × Y where
  toFun a := (a.vector, a.central)
  invFun a := ⟨a.1, a.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

instance [Fintype V] [Fintype Y] : Fintype (CentralExtension β) :=
  Fintype.ofEquiv (V × Y) (equivProd β).symm

lemma card [Fintype V] [Fintype Y] :
    Fintype.card (CentralExtension β) = Fintype.card V * Fintype.card Y := by
  rw [Fintype.card_congr (equivProd β), Fintype.card_prod]

def centerEmbedding : Multiplicative Y →* CentralExtension β where
  toFun z := ⟨0, z.toAdd⟩
  map_one' := rfl
  map_mul' z w := by apply ext <;> simp

lemma centerEmbedding_injective : Function.Injective (centerEmbedding β) := by
  intro z w h
  exact congrArg central h

lemma centerEmbedding_mem_center (z : Multiplicative Y) :
    centerEmbedding β z ∈ Subgroup.center (CentralExtension β) := by
  rw [Subgroup.mem_center_iff]
  intro a
  apply ext <;> simp [centerEmbedding, add_comm]

def vectorProjection : CentralExtension β →* Multiplicative V where
  toFun a := Multiplicative.ofAdd a.vector
  map_one' := rfl
  map_mul' a b := rfl

lemma vectorProjection_surjective : Function.Surjective (vectorProjection β) := by
  intro v
  exact ⟨⟨v.toAdd, 0⟩, rfl⟩

lemma range_centerEmbedding_eq_ker_vectorProjection :
    (centerEmbedding β).range = (vectorProjection β).ker := by
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    have hv : a.vector = 0 := h
    refine ⟨Multiplicative.ofAdd a.central, ?_⟩
    apply ext
    · exact hv.symm
    · rfl

noncomputable def quotientCenterEquiv :
    (CentralExtension β) ⧸ (vectorProjection β).ker ≃* Multiplicative V :=
  QuotientGroup.quotientKerEquivOfSurjective _ (vectorProjection_surjective β)

open scoped commutatorElement in
lemma commutator_formula (a b : CentralExtension β) :
    ⁅a,b⁆ = ⟨0, β a.vector b.vector - β b.vector a.vector⟩ := by
  rw [commutatorElement_def]
  apply ext
  · simp
  · simp only [mul_central, mul_vector, inv_vector, inv_central, map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply]
    abel

def liftedAutomorphism (g : V ≃ₗ[F] V)
    (hg : ∀ v w, β (g v) (g w) = β v w) : MulAut (CentralExtension β) where
  toFun a := ⟨g a.vector, a.central⟩
  invFun a := ⟨g.symm a.vector, a.central⟩
  left_inv a := by apply ext <;> simp
  right_inv a := by apply ext <;> simp
  map_mul' a b := by apply ext <;> simp [hg]

@[simp] lemma liftedAutomorphism_vector (g : V ≃ₗ[F] V)
    (hg : ∀ v w, β (g v) (g w) = β v w) (a : CentralExtension β) :
    (liftedAutomorphism β g hg a).vector = g a.vector := rfl

@[simp] lemma liftedAutomorphism_central (g : V ≃ₗ[F] V)
    (hg : ∀ v w, β (g v) (g w) = β v w) (a : CentralExtension β) :
    (liftedAutomorphism β g hg a).central = a.central := rfl

def actionHom {H : Type*} [Group H] (ρ : H →* V ≃ₗ[F] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) : H →* MulAut (CentralExtension β) where
  toFun g := liftedAutomorphism β (ρ g) (hρ g)
  map_one' := by
    apply MulEquiv.ext
    intro a
    apply ext <;> simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro a
    apply ext <;> simp

def vectorAction {H : Type*} [Group H] (ρ : H →* V ≃ₗ[F] V) :
    H →* MulAut (Multiplicative V) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (ρ g v.toAdd)
      invFun := fun v => Multiplicative.ofAdd ((ρ g).symm v.toAdd)
      left_inv := by intro v; change (ρ g).symm (ρ g v.toAdd) = v.toAdd; simp
      right_inv := by intro v; change ρ g ((ρ g).symm v.toAdd) = v.toAdd; simp
      map_mul' := by
        intro v w
        change ρ g (v.toAdd + w.toAdd) = ρ g v.toAdd + ρ g w.toAdd
        simp }
  map_one' := by
    apply MulEquiv.ext
    intro v
    change ρ 1 v.toAdd = v.toAdd
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro v
    change ρ (g * h) v.toAdd = ρ g (ρ h v.toAdd)
    simp

abbrev construction {H : Type*} [Group H] (ρ : H →* V ≃ₗ[F] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :=
  (CentralExtension β) ⋊[actionHom β ρ hρ] H

def constructionVectorProjection {H : Type*} [Group H] (ρ : H →* V ≃ₗ[F] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :
    construction β ρ hρ →* (Multiplicative V) ⋊[vectorAction ρ] H :=
  SemidirectProduct.map (vectorProjection β) (MonoidHom.id H) (by
    intro g
    ext a
    rfl)

lemma constructionVectorProjection_surjective {H : Type*} [Group H]
    (ρ : H →* V ≃ₗ[F] V) (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :
    Function.Surjective (constructionVectorProjection β ρ hρ) := by
  intro a
  exact ⟨⟨⟨a.left.toAdd, 0⟩, a.right⟩, rfl⟩

lemma construction_card {H : Type*} [Group H] [Fintype H] [Fintype V] [Fintype Y]
    (ρ : H →* V ≃ₗ[F] V) (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :
    Nat.card (construction β ρ hρ) = Nat.card V * Nat.card Y * Nat.card H := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_congr (equivProd β), Nat.card_prod]

def constructionCenterEmbedding {H : Type*} [Group H] (ρ : H →* V ≃ₗ[F] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :
    Multiplicative Y →* construction β ρ hρ :=
  SemidirectProduct.inl.comp (centerEmbedding β)

lemma range_constructionCenterEmbedding {H : Type*} [Group H]
    (ρ : H →* V ≃ₗ[F] V) (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :
    (constructionCenterEmbedding β ρ hρ).range = (constructionVectorProjection β ρ hρ).ker := by
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    have hv : a.left.vector = 0 := congrArg (fun b => b.left.toAdd) h
    have hg : a.right = 1 := congrArg SemidirectProduct.right h
    refine ⟨Multiplicative.ofAdd a.left.central, ?_⟩
    apply SemidirectProduct.ext
    · apply ext
      · exact hv.symm
      · rfl
    · exact hg.symm

noncomputable def constructionQuotientCenterEquiv {H : Type*} [Group H]
    (ρ : H →* V ≃ₗ[F] V) (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w) :
    (construction β ρ hρ) ⧸ (constructionVectorProjection β ρ hρ).ker ≃*
      (Multiplicative V) ⋊[vectorAction ρ] H :=
  QuotientGroup.quotientKerEquivOfSurjective _ (constructionVectorProjection_surjective β ρ hρ)

lemma constructionCenterEmbedding_mem_center {H : Type*} [Group H]
    (ρ : H →* V ≃ₗ[F] V) (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)
    (z : Multiplicative Y) :
    constructionCenterEmbedding β ρ hρ z ∈ Subgroup.center (construction β ρ hρ) := by
  rw [Subgroup.mem_center_iff]
  intro a
  apply SemidirectProduct.ext
  · apply ext
    · change a.left.vector + (ρ a.right) 0 = 0 + (ρ 1) a.left.vector
      simp
    · change a.left.central + z.toAdd + β a.left.vector ((ρ a.right) 0) =
        z.toAdd + a.left.central + β 0 ((ρ 1) a.left.vector)
      simp [add_comm]
  · change a.right * 1 = 1 * a.right
    simp

end CentralExtension
end SelectionLeinster
