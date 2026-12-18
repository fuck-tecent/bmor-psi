import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamily
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSingleFactor
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterQuotientCenter

namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [Fintype γ] (d l : S → ℕ)

def familyVectorEquiv : VectorSemidirect (familyAction d l) ≃* (∀ s, SingleFactor (d s) (l s)) where
  toFun a s := ⟨Multiplicative.ofAdd (a.left.toAdd s), a.right s⟩
  invFun a := ⟨Multiplicative.ofAdd (fun s => (a s).left.toAdd), fun s => (a s).right⟩
  left_inv a := by apply SemidirectProduct.ext <;> rfl
  right_inv a := by funext s; apply SemidirectProduct.ext <;> rfl
  map_mul' a b := by funext s; apply SemidirectProduct.ext <;> rfl

theorem familyVector_normalCenterless (hd : ∀ s, 3 ≤ d s) :
    NormalCenterless (VectorSemidirect (familyAction d l)) := by
  classical
  apply NormalCenterless.ofMulEquiv (Q := ∀ s, SingleFactor (d s) (l s)) (familyVectorEquiv d l)
  exact normalCenterless_pi (fun s => singleFactor_normalCenterless (d s) (l s) (hd s))

theorem familyConstruction_center_quotient (hd : ∀ s, 3 ≤ d s)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))
    (N : Subgroup (familyConstruction d l M)) [N.Normal] :
    Subgroup.center ((familyConstruction d l M) ⧸ N) =
      (CentralExtension.constructionVectorProjection (familyBilinear d l M)
        (familyAction d l) (familyBilinear_invariant d l M)).ker.map (QuotientGroup.mk' N) := by
  apply quotient_center_eq_image_kernel _
    (CentralExtension.constructionVectorProjection_surjective _ _ _)
  · rw [← CentralExtension.range_constructionCenterEmbedding]
    rintro z ⟨y, rfl⟩
    exact CentralExtension.constructionCenterEmbedding_mem_center _ _ _ y
  · exact familyVector_normalCenterless d l hd

end SelectionLeinster
