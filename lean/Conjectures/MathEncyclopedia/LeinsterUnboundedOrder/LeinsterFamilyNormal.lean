import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyCenter
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyFixed
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSplitNormal
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPairingRadical

namespace SelectionLeinster

open scoped commutatorElement

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

def familyProjection : familyConstruction d l M →* (∀ s, SingleFactor (d s) (l s)) :=
  (familyVectorEquiv d l).toMonoidHom.comp
    (CentralExtension.constructionVectorProjection (familyBilinear d l M)
      (familyAction d l) (familyBilinear_invariant d l M))

lemma familyProjection_surjective : Function.Surjective (familyProjection d l M) :=
  (familyVectorEquiv d l).surjective.comp
    (CentralExtension.constructionVectorProjection_surjective _ _ _)

@[simp] lemma familyProjection_vector (x : familyConstruction d l M) (s : S) :
    ((familyProjection d l M x) s).left.toAdd = x.left.vector s := rfl
@[simp] lemma familyProjection_right (x : familyConstruction d l M) (s : S) :
    ((familyProjection d l M x) s).right = x.right s := rfl

lemma construction_commutator_pure {V Y H : Type*} [AddCommGroup V] [AddCommGroup Y]
    [Module (ZMod 2) V] [Module (ZMod 2) Y] [Group H]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] Y) (ρ : H →* V ≃ₗ[ZMod 2] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)
    (x : CentralExtension.CGroup β ρ hρ) (hx : x.right = 1) (v : V) :
    ⁅x,CentralExtension.pure β ρ hρ v⁆ =
      CentralExtension.centralLift β ρ hρ (β x.left.vector v - β v x.left.vector) := by
  rw [CentralExtension.right_one β ρ hρ x hx]
  change ⁅SemidirectProduct.inl x.left,SemidirectProduct.inl (⟨v,0⟩ : CentralExtension β)⁆ = _
  rw [← map_commutatorElement,CentralExtension.commutator_formula]
  rfl

lemma normal_construction_radical {V Y H : Type*} [AddCommGroup V] [AddCommGroup Y]
    [Module (ZMod 2) V] [Module (ZMod 2) Y] [Group H]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] Y) (ρ : H →* V ≃ₗ[ZMod 2] V)
    (hρ : ∀ g v w, β (ρ g v) (ρ g w) = β v w)
    (N : Subgroup (CentralExtension.CGroup β ρ hρ)) [N.Normal]
    (x : CentralExtension.CGroup β ρ hρ) (hx : x ∈ N) (hr : x.right = 1) (v : V) :
    β x.left.vector v - β v x.left.vector ∈ CentralExtension.normalCentral β ρ hρ N := by
  have h := Subgroup.commutator_le_left N ⊤
    (Subgroup.commutator_mem_commutator hx
      (Subgroup.mem_top (CentralExtension.pure β ρ hρ v)))
  rwa [construction_commutator_pure β ρ hρ x hr] at h

lemma familyProjection_lift_single (N : Subgroup (familyConstruction d l M))
    (s : S) (v : PairedModule (Fin (d s)) (Fin (l s)))
    (h : (Pi.mulSingle s (SemidirectProduct.inl (Multiplicative.ofAdd v) : SingleFactor (d s) (l s)) : ∀ t, SingleFactor (d t) (l t)) ∈
      N.map (familyProjection d l M)) :
    ∃ x ∈ N, x.right = 1 ∧ x.left.vector = familySingle d l s v := by
  obtain ⟨x,hx,hq⟩ := h
  refine ⟨x,hx,?_,?_⟩
  · funext t
    have h := congrArg (fun a => (a t).right) hq
    by_cases ht : t = s
    · subst t
      simpa using h
    · simpa [Pi.mulSingle_eq_of_ne ht] using h
  · funext t
    have h := congrArg (fun a => (a t).left.toAdd) hq
    by_cases ht : t = s
    · subst t
      simpa [familySingle] using h
    · simpa [Pi.mulSingle_eq_of_ne ht,familySingle,Pi.single_eq_of_ne ht] using h

theorem family_normal_right_eq_one (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s)))
    (N : Subgroup (familyConstruction d l M)) [N.Normal]
    (hZ : CentralExtension.normalCentral (familyBilinear d l M)
      (familyAction d l) (familyBilinear_invariant d l M) N ≠ ⊤) :
    ∀ x ∈ N, x.right = 1 := by
  let K : Subgroup (∀ s, SingleFactor (d s) (l s)) := N.map (familyProjection d l M)
  haveI : K.Normal := Subgroup.Normal.map inferInstance _ (familyProjection_surjective d l M)
  have hnottop : ∀ s, K.comap (MonoidHom.mulSingle (fun s => SingleFactor (d s) (l s)) s) ≠ ⊤ := by
    intro s hs
    apply hZ
    apply family_single_commutators_force_top d l M s (by have := hd s; omega) (hM s)
    intro v w
    have hv : Pi.mulSingle s (SemidirectProduct.inl (Multiplicative.ofAdd v) : SingleFactor (d s) (l s)) ∈ K := by
      have h : (SemidirectProduct.inl (Multiplicative.ofAdd v) : SingleFactor (d s) (l s)) ∈
          K.comap (MonoidHom.mulSingle (fun s => SingleFactor (d s) (l s)) s) := by rw [hs]; trivial
      exact h
    obtain ⟨x,hx,hr,hv⟩ := familyProjection_lift_single d l M N s v hv
    have h := normal_construction_radical (familyBilinear d l M) (familyAction d l)
      (familyBilinear_invariant d l M) N x hx hr (familySingle d l s w)
    simpa only [hv] using h
  intro x hx
  funext s
  let Ns := K.comap (MonoidHom.mulSingle (fun s => SingleFactor (d s) (l s)) s)
  haveI : Ns.Normal := inferInstance
  letI : Nontrivial (Fin (d s)) :=
    ⟨⟨⟨0,by have := hd s; omega⟩,⟨1,by have := hd s; omega⟩,
      by intro h; have := congrArg Fin.val h; simp at this⟩⟩
  letI := sl_f2_simple (ι := Fin (d s)) (by simpa using hd s)
  have hNF : NoFixedSubquotients (pairedAction (ι := Fin (d s)) (κ := Fin (l s))) := by
    intro W hW v hv
    exact paired_no_fixed_quotient ⟨0,by have := hd s; omega⟩ (by simpa using hd s) W hW v hv
  have hclass := normal_semidirect_classification (pairedAction (ι := Fin (d s)) (κ := Fin (l s))) hNF Ns
  rcases hclass with ht | hv
  · exact (hnottop s ht).elim
  · have hxK : familyProjection d l M x ∈ K := Subgroup.mem_map_of_mem _ hx
    have hxNs : (familyProjection d l M x) s ∈ Ns :=
      (normal_pi_mem_iff (fun s => singleFactor_normalCenterless (d s) (l s) (hd s)) K _).mp hxK s
    rw [hv] at hxNs
    exact hxNs.1

end SelectionLeinster
