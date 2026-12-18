import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyNormal
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyCount
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterGaussianSubspaceSum
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterEvaluation
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyWeight
import Mathlib.GroupTheory.Index

namespace SelectionLeinster

section NormalProducts

variable {S : Type*} [Fintype S] [DecidableEq S] {H : S → Type*} [∀ s, Group (H s)]

abbrev NormalSubs (G : Type*) [Group G] := {N : Subgroup G // N.Normal}

def productNormalSubgroup (K : ∀ s, NormalSubs (H s)) : NormalSubs (∀ s, H s) :=
  ⟨Subgroup.pi Set.univ (fun s => (K s).1), ⟨fun a ha b s _ =>
    (K s).2.conj_mem (a s) (ha s (Set.mem_univ s)) (b s)⟩⟩

def productNormalEquiv (hH : ∀ s, NormalCenterless (H s)) :
    NormalSubs (∀ s, H s) ≃ (∀ s, NormalSubs (H s)) where
  toFun N s := ⟨N.1.comap (MonoidHom.mulSingle H s), by
    letI : N.1.Normal := N.2
    infer_instance⟩
  invFun := productNormalSubgroup
  left_inv N := by
    apply Subtype.ext
    ext a
    letI : N.1.Normal := N.2
    exact ⟨fun ha => (normal_pi_mem_iff hH N.1 a).2 fun s => ha s (Set.mem_univ s),
      fun ha s _ => (normal_pi_mem_iff hH N.1 a).1 ha s⟩
  right_inv K := by
    funext s
    apply Subtype.ext
    ext x
    constructor
    · intro h
      have hh := h s (Set.mem_univ s)
      simpa using hh
    · intro h t _
      by_cases ht : t = s
      · subst t
        simpa using h
      · change Pi.mulSingle s x t ∈ (K t).1
        rw [Pi.mulSingle_eq_of_ne ht]
        exact (K t).1.one_mem

theorem card_productNormalSubgroup (K : ∀ s, NormalSubs (H s)) :
    Nat.card (productNormalSubgroup K).1 = ∏ s, Nat.card (K s).1 := by
  let e : (productNormalSubgroup K).1 ≃ (∀ s, (K s).1) :=
    { toFun := fun a s => ⟨a.1 s, a.2 s (Set.mem_univ s)⟩
      invFun := fun a => ⟨fun s => (a s).1, fun s _ => (a s).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]

end NormalProducts

section Pullback

variable {G Q : Type*} [Group G] [Group Q]

def normalOverKerEquiv (f : G →* Q) (hf : Function.Surjective f) :
    {N : Subgroup G // N.Normal ∧ f.ker ≤ N} ≃ NormalSubs Q where
  toFun N := ⟨N.1.map f, Subgroup.Normal.map N.2.1 f hf⟩
  invFun K := ⟨K.1.comap f, ⟨K.2.comap f, f.ker_le_comap K.1⟩⟩
  left_inv N := Subtype.ext (Subgroup.comap_map_eq_self N.2.2)
  right_inv K := Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hf K.1)

theorem card_comap_mul_ker [Finite G] [Finite Q] (f : G →* Q)
    (hf : Function.Surjective f) (K : Subgroup Q) :
    Nat.card (K.comap f) = Nat.card f.ker * Nat.card K := by
  let g : K.comap f →* K :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x.1 y.1) }
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hf y.1
    refine ⟨⟨x,?_⟩, Subtype.ext hx⟩
    change f x ∈ K
    exact hx.symm ▸ y.2
  have hker : g.ker = f.ker.subgroupOf (K.comap f) := by
    ext x
    change g x = 1 ↔ f x.1 = 1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [← Subgroup.card_ker_mul_card_of_surjective hg, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (f.ker_le_comap K)).toEquiv]

theorem card_map_mul_equiv (e : G ≃* Q) (N : Subgroup G) :
    Nat.card N = Nat.card (N.map e.toMonoidHom) :=
  Nat.card_congr (N.equivMapOfInjective e.toMonoidHom e.injective).toEquiv

end Pullback

section Factor

variable {V H : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Group H] [Nontrivial H]
    (ρ : H →* V ≃ₗ[ZMod 2] V)

abbrev StableVectorSubmodules :=
  {W : Submodule (ZMod 2) V // ∀ g : H, ∀ v ∈ W, ρ g v ∈ W}

lemma vectorSubgroup_ne_top (W : Submodule (ZMod 2) V) :
    vectorSubgroup ρ W ≠ ⊤ := by
  intro h
  obtain ⟨g,hg⟩ := exists_ne (1 : H)
  have hh : (SemidirectProduct.inr g : VectorSemidirect ρ) ∈ vectorSubgroup ρ W := by
    rw [h]; trivial
  exact hg hh.1

lemma vectorNormalSubmodule_subgroup (W : Submodule (ZMod 2) V) :
    vectorNormalSubmodule ρ (vectorSubgroup ρ W) = W := by
  ext v
  exact ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

omit [Nontrivial H] in
noncomputable def factorNormalEquiv [IsSimpleGroup H] (hρ : NoFixedSubquotients ρ) :
    NormalSubs (VectorSemidirect ρ) ≃ Option (StableVectorSubmodules ρ) := by
  classical
  refine {
    toFun := fun N => if N.1 = ⊤ then none else some
      ⟨vectorNormalSubmodule ρ N.1, @vectorNormalSubmodule_stable _ _ _ _ _ ρ N.1 N.2⟩
    invFun := fun
      | none => ⟨⊤, inferInstance⟩
      | some W => ⟨vectorSubgroup ρ W.1, vectorSubgroup_normal ρ W.1 W.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro N
    dsimp only
    by_cases h : N.1 = ⊤
    · rw [if_pos h]
      exact Subtype.ext h.symm
    · rw [if_neg h]
      letI : N.1.Normal := N.2
      exact Subtype.ext ((normal_semidirect_classification ρ hρ N.1).resolve_left h).symm
  · intro x
    cases x
    · simp
    · rename_i W
      dsimp only
      rw [if_neg (vectorSubgroup_ne_top ρ W.1), Option.some.injEq]
      exact Subtype.ext (vectorNormalSubmodule_subgroup ρ W.1)

omit [Nontrivial H] in
theorem sum_card_product_normals {S : Type*} [Fintype S] [DecidableEq S]
    {K : S → Type*} [∀ s, Group (K s)] [∀ s, Finite (K s)]
    (hK : ∀ s, NormalCenterless (K s)) :
    letI : Fintype (NormalSubs (∀ s, K s)) := Fintype.ofFinite _
    letI (s : S) : Fintype (NormalSubs (K s)) := Fintype.ofFinite _
    (∑ N : NormalSubs (∀ s, K s), Nat.card N.1) =
      ∏ s, ∑ N : NormalSubs (K s), Nat.card N.1 := by
  classical
  letI : Fintype (NormalSubs (∀ s, K s)) := Fintype.ofFinite _
  letI (s : S) : Fintype (NormalSubs (K s)) := Fintype.ofFinite _
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (productNormalEquiv hK).symm
    (fun x => ∏ s, Nat.card (x s).1) (fun N => Nat.card N.1) (by
      intro x
      exact (card_productNormalSubgroup x).symm)).symm

end Factor

local instance finite_single_factor (d l : ℕ) : Finite (SingleFactor d l) := by
  letI : Finite (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
    Finite.of_injective (fun f => (f : (Fin d → ZMod 2) → ZMod 2)) DFunLike.coe_injective
  exact Finite.of_equiv _ (SemidirectProduct.equivProd (φ := CentralExtension.vectorAction
    (pairedAction (ι := Fin d) (κ := Fin l)))).symm

open scoped BigOperators in
theorem sum_card_single_factor (d l : ℕ) (hd : 3 ≤ d) :
    letI : Fintype (NormalSubs (SingleFactor d l)) := Fintype.ofFinite _
    (∑ N : NormalSubs (SingleFactor d l), Nat.card N.1) =
      Nat.card (SingleFactor d l) + (LeinsterLattice.phi l (2^d))^2 := by
  classical
  letI : Finite (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
    Finite.of_injective (fun f => (f : (Fin d → ZMod 2) → ZMod 2)) DFunLike.coe_injective
  letI : Nontrivial (Fin d) :=
    ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro h; have hh := congrArg Fin.val h; simp at hh⟩⟩
  have hdim : 3 ≤ Fintype.card (Fin d) := by simpa using hd
  letI := sl_f2_simple (ι := Fin d) hdim
  let ρ := pairedAction (ι := Fin d) (κ := Fin l)
  have hρ : NoFixedSubquotients ρ := by
    intro W hW v hv
    exact paired_no_fixed_quotient ⟨0,by omega⟩ hdim W hW v hv
  let e := factorNormalEquiv ρ hρ
  letI : Fintype (NormalSubs (VectorSemidirect ρ)) :=
    @Fintype.ofFinite (NormalSubs (SingleFactor d l)) inferInstance
  letI : Fintype (StableVectorSubmodules ρ) := Fintype.ofFinite _
  let F : Option (StableVectorSubmodules ρ) → ℕ := fun x => match x with
    | none => Nat.card (SingleFactor d l)
    | some W => Nat.card W.1
  have he := Fintype.sum_equiv e.symm F (fun N => Nat.card N.1) (by
    intro x
    cases x with
    | none =>
      change Nat.card (SingleFactor d l) = Nat.card (⊤ : Subgroup (SingleFactor d l))
      exact Subgroup.card_top.symm
    | some W => exact (card_vectorSubgroup ρ W.1).symm)
  rw [← he, Fintype.sum_option]
  congr 1
  let e' : StableVectorSubmodules ρ ≃
      Submodule (ZMod 2) (Fin l → ZMod 2) × Submodule (ZMod 2) (Fin l → ZMod 2) :=
    stablePairedEquiv (κ := Fin l) (⟨0,by omega⟩ : Fin d) hdim
  have he' := Fintype.sum_equiv e'.symm
    (fun x => (Nat.card x.1)^d * (Nat.card x.2)^d)
    (fun W : StableVectorSubmodules ρ => Nat.card W.1) (by
      intro x
      change _ = Nat.card (pairedSubmodule (ι := Fin d) x.1 x.2)
      simpa using (card_pairedSubmodule (ι := Fin d) x.1 x.2).symm)
  have hf : (∑ p : Submodule (ZMod 2) (Fin l → ZMod 2), (Nat.card p)^d) =
      LeinsterLattice.phi l (2^d) := LeinsterLattice.gaussian_subspace_weight_sum l d
  change (∑ W : StableVectorSubmodules ρ, Nat.card W.1) = _
  rw [← he', Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hf]
  rw [← Finset.sum_mul, hf, pow_two]

open scoped BigOperators in
theorem extension_polynomial_eval_zero {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (r : NormalSubgroups G → ℕ)
    (hr : ∀ N : NormalSubgroups G, r N = 0 ↔ K ≤ N.1) :
    letI : Fintype (NormalSubs (G ⧸ K)) := Fintype.ofFinite _
    (extensionPolynomial G K r).eval 0 =
      (∑ N : NormalSubs (G ⧸ K), (Nat.card N.1 : ℚ)) := by
  classical
  letI : Fintype (NormalSubs (G ⧸ K)) := Fintype.ofFinite _
  letI : Fintype (NormalSubgroups G) := Fintype.ofFinite _
  letI : Fintype {N : NormalSubgroups G // r N = 0} := Fintype.ofFinite _
  let j : {N : NormalSubgroups G // r N = 0} ≃
      {N : Subgroup G // N.Normal ∧ (QuotientGroup.mk' K).ker ≤ N} :=
    { toFun := fun N =>
        ⟨N.1.1, N.1.2, by simpa using (hr N.1).1 N.2⟩
      invFun := fun N => ⟨⟨N.1,N.2.1⟩, (hr ⟨N.1,N.2.1⟩).2 (by simpa using N.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := j.trans (normalOverKerEquiv (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K))
  simp only [extensionPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  calc
    _ = ∑ N : NormalSubgroups G, if r N = 0 then
        (Nat.card ((N.1 ⊔ K).map (QuotientGroup.mk' K)) : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro N _
          by_cases h : r N = 0 <;> simp [h]
    _ = ∑ N : {N : NormalSubgroups G // r N = 0},
        (Nat.card ((N.1.1 ⊔ K).map (QuotientGroup.mk' K)) : ℚ) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype _ (by simp)
            (fun N : NormalSubgroups G => (Nat.card ((N.1 ⊔ K).map (QuotientGroup.mk' K)) : ℚ))
    _ = _ := by
          apply Fintype.sum_equiv e
          intro N
          change (Nat.card ((N.1.1 ⊔ K).map (QuotientGroup.mk' K)) : ℚ) =
            (Nat.card (N.1.1.map (QuotientGroup.mk' K)) : ℚ)
          rw [sup_eq_left.mpr ((hr N.1).1 N.2)]

section FullCenter

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

noncomputable def familyQuotientEquiv :
    (familyConstruction d l M ⧸ familyKernel d l M) ≃*
      (∀ s, SingleFactor (d s) (l s)) :=
  (CentralExtension.constructionQuotientCenterEquiv (familyBilinear d l M)
    (familyAction d l) (familyBilinear_invariant d l M)).trans (familyVectorEquiv d l)

lemma familyKer_le_iff (N : Subgroup (familyConstruction d l M)) :
    familyKernel d l M ≤ N ↔ familyCentral d l M N = ⊤ := by
  constructor
  · intro h
    apply top_le_iff.mp
    intro z _
    exact h (show CentralExtension.centralLift (familyBilinear d l M)
      (familyAction d l) (familyBilinear_invariant d l M) z ∈ familyKernel d l M by rfl)
  · intro h
    rintro z hz
    change z ∈ (CentralExtension.constructionVectorProjection (familyBilinear d l M)
      (familyAction d l) (familyBilinear_invariant d l M)).ker at hz
    rw [← CentralExtension.range_constructionCenterEmbedding] at hz
    rcases hz with ⟨t, rfl⟩
    change t.toAdd ∈ familyCentral d l M N
    rw [h]; trivial

set_option maxHeartbeats 2500000 in
open scoped BigOperators in
theorem familyConstantCoefficient (hd : ∀ s, 3 ≤ d s)
    [Finite (familyConstruction d l M)] :
    letI : Fintype (FamilyNormalAt d l M ⊤) := Fintype.ofFinite _
    (∑ N : FamilyNormalAt d l M ⊤, familyNormalCoefficient d l M N.1) =
      ∏ s, (Nat.card (SingleFactor (d s) (l s)) +
        (LeinsterLattice.phi (l s) (2^(d s)))^2) := by
  classical
  let K := familyKernel d l M
  let f : familyConstruction d l M →* (∀ s, SingleFactor (d s) (l s)) :=
    (familyQuotientEquiv d l M).toMonoidHom.comp (QuotientGroup.mk' (familyKernel d l M))
  have hf : Function.Surjective f :=
    (familyQuotientEquiv d l M).surjective.comp (QuotientGroup.mk'_surjective K)
  have hker : f.ker = K := by
    ext x
    rw [← QuotientGroup.ker_mk' K]
    change (familyQuotientEquiv d l M) (QuotientGroup.mk' K x) = 1 ↔
      QuotientGroup.mk' K x = 1
    simp
  let j : FamilyNormalAt d l M ⊤ ≃ {N : Subgroup (familyConstruction d l M) // N.Normal ∧ f.ker ≤ N} :=
    { toFun := fun N => ⟨N.1,N.2.1,by rw [hker]; exact (familyKer_le_iff d l M N.1).2 N.2.2⟩
      invFun := fun N => ⟨N.1,N.2.1,(familyKer_le_iff d l M N.1).1 (show K ≤ N.1 by rw [← hker]; exact N.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : FamilyNormalAt d l M ⊤ ≃ NormalSubs (∀ s, SingleFactor (d s) (l s)) :=
    j.trans (@normalOverKerEquiv (familyConstruction d l M) (∀ s, SingleFactor (d s) (l s))
      inferInstance inferInstance f hf)
  letI : Fintype (FamilyNormalAt d l M ⊤) := Fintype.ofFinite _
  letI : Fintype (NormalSubs (∀ s, SingleFactor (d s) (l s))) := Fintype.ofFinite _
  have hs := Fintype.sum_equiv e (fun N => familyNormalCoefficient d l M N.1)
      (fun N => Nat.card N.1) (by
    intro N
    have hNK : K ≤ N.1 := (familyKer_le_iff d l M N.1).2 N.2.2
    let Q : Type _ := ∀ s, SingleFactor (d s) (l s)
    let iso : (familyConstruction d l M ⧸ K) ≃* Q := familyQuotientEquiv d l M
    let U : Subgroup (familyConstruction d l M ⧸ K) := N.1.map (QuotientGroup.mk' K)
    let V : Subgroup Q := U.map iso.toMonoidHom
    have hV : V = (N.1.map f : Subgroup Q) := by
      dsimp only [V,U]
      rw [Subgroup.map_map]
    change Nat.card ((N.1 ⊔ K).map (QuotientGroup.mk' K)) = Nat.card (N.1.map f : Subgroup Q)
    rw [sup_eq_left.mpr hNK, ← hV]
    exact @card_map_mul_equiv (familyConstruction d l M ⧸ K) Q inferInstance inferInstance iso U)
  rw [hs, sum_card_product_normals (fun s => singleFactor_normalCenterless _ _ (hd s))]
  apply Finset.prod_congr rfl
  intro s _
  exact sum_card_single_factor _ _ (hd s)

end FullCenter

end SelectionLeinster
