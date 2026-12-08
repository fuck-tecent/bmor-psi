import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M592
namespace Erdos1162

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

theorem exists_span_range_eq_top_pi {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {e t : ℕ} (het : e ≤ t) : ∃ u : Fin t → Fin e → S, Submodule.span R (Set.range u) = ⊤ := by
  classical
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  refine ⟨fun i => if h : (i : ℕ) < e then Pi.single ⟨i, h⟩ s else 0,
    eq_top_iff.mpr fun y _ => ?_⟩
  rw [← Finset.univ_sum_single y]
  refine sum_mem fun j _ => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    ((IsSimpleModule.span_singleton_eq_top R hs).ge (Submodule.mem_top : y j ∈ (⊤ : Submodule R S)))
  rw [← ha, Pi.single_smul']
  refine Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨j, j.2.trans_le het⟩, ?_⟩)
  dsimp only
  rw [dite_eq_left j.2]

theorem exists_span_range_eq_isotypicComponent [Finite M] [IsSemisimpleModule R M] {t : ℕ}
    {c : isotypicComponents R M} (hc : isotypicMultiplicity c ≤ t) :
    ∃ v : Fin t → M, Submodule.span R (Set.range v) = (c : Submodule R M) := by
  obtain ⟨κ⟩ := nonempty_isotypicConstituents R M
  obtain ⟨u, hu⟩ := exists_span_range_eq_top_pi (R := R) (S := ↥(κ.constituent c)) hc
  have hf : LinearMap.range ((c : Submodule R M).subtype ∘ₗ (κ.linearEquiv c).symm.toLinearMap) =
      (c : Submodule R M) := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  refine ⟨((c : Submodule R M).subtype ∘ₗ (κ.linearEquiv c).symm.toLinearMap) ∘ u, ?_⟩
  rw [Set.range_comp, Submodule.span_image, hu, Submodule.map_top, hf]

theorem exists_smul_isotypicComponent_projection [Finite M] [IsSemisimpleModule R M]
    (c : isotypicComponents R M) :
    ∃ r : R, (∀ x ∈ (c : Submodule R M), r • x = x) ∧
      ∀ c' : isotypicComponents R M, c' ≠ c → ∀ x ∈ (c' : Submodule R M), r • x = 0 := by
  classical
  have := Fintype.ofFinite M
  have hcompl : IsCompl (c : Submodule R M)
      (sSup (isotypicComponents R M \ {(c : Submodule R M)})) := by
    refine ⟨sSupIndep_isotypicComponents R M c.2, codisjoint_iff.mpr ?_⟩
    rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem c.2,
      sSup_isotypicComponents]
  have hcinv : (c : Submodule R M).IsFullyInvariant := .of_mem_isotypicComponents c.2
  have hNinv : (sSup (isotypicComponents R M \ {(c : Submodule R M)})).IsFullyInvariant :=
    isFullyInvariant_iff_sSup_isotypicComponents.mpr ⟨_, Set.sdiff_subset, rfl⟩
  have hcomm (f : Module.End R M) (x : M) :
      Submodule.projection (c : Submodule R M) _ hcompl (f x) =
        f (Submodule.projection (c : Submodule R M) _ hcompl x) := by
    have h : ⊤ ≤ LinearMap.eqLocus (Submodule.projection (c : Submodule R M) _ hcompl ∘ₗ f)
        (f ∘ₗ Submodule.projection (c : Submodule R M) _ hcompl) := by
      rw [← hcompl.sup_eq_top, sup_le_iff]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.projection_apply_of_mem_left hcompl
            (show f y ∈ (c : Submodule R M) from hcinv f hy),
          Submodule.projection_apply_of_mem_left hcompl hy]
      · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.projection_apply_of_mem_right hcompl
            (show f y ∈ sSup (isotypicComponents R M \ {(c : Submodule R M)}) from hNinv f hy),
          Submodule.projection_apply_of_mem_right hcompl hy, map_zero]
    exact LinearMap.mem_eqLocus.mp (h Submodule.mem_top)
  let F : Module.End (Module.End R M) M :=
    { toFun := Submodule.projection (c : Submodule R M) _ hcompl
      map_add' := (Submodule.projection (c : Submodule R M) _ hcompl).map_add
      map_smul' := fun f x => hcomm f x }
  obtain ⟨r, hr⟩ := jacobson_density F Finset.univ
  refine ⟨r, fun x hx => ?_, fun c' hc' x hx => ?_⟩
  · rw [← hr x (Finset.mem_univ x)]
    exact Submodule.projection_apply_of_mem_left hcompl hx
  · rw [← hr x (Finset.mem_univ x)]
    exact Submodule.projection_apply_of_mem_right hcompl (le_sSup (Set.mem_sdiff_of_mem c'.2
      fun h => hc' (Subtype.ext (Set.mem_singleton_iff.mp h))) hx)

variable (R M) in

theorem exists_span_range_eq_smallMultiplicityPart [Finite M] [IsSemisimpleModule R M] (t : ℕ) :
    ∃ v : Fin t → M, Submodule.span R (Set.range v) = smallMultiplicityPart R M t := by
  classical
  have := Fintype.ofFinite (smallMultiplicityComponents R M t)
  choose w hw using fun c : smallMultiplicityComponents R M t =>
    exists_span_range_eq_isotypicComponent (t := t) (c := c.1) c.2
  choose r hr₁ hr₂ using fun c : isotypicComponents R M =>
    exists_smul_isotypicComponent_projection c
  have hmem (c : smallMultiplicityComponents R M t) (i : Fin t) :
      w c i ∈ ((c : isotypicComponents R M) : Submodule R M) := by
    rw [← hw c]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨fun i => ∑ c : smallMultiplicityComponents R M t, w c i, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact sum_mem fun c _ => le_smallMultiplicityPart c.2 (hmem c i)
  · unfold smallMultiplicityPart
    refine iSup₂_le fun c hc => (hw ⟨c, hc⟩).symm.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have h : r c • ∑ c' : smallMultiplicityComponents R M t, w c' i = w ⟨c, hc⟩ i := by
      rw [Finset.smul_sum, Finset.sum_eq_single ⟨c, hc⟩]
      · exact hr₁ c _ (hmem ⟨c, hc⟩ i)
      · intro c' _ hne
        exact hr₂ c c'.1 (fun h => hne (Subtype.ext h)) _ (hmem c' i)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Erdos1162
end M592

section M593
namespace Erdos1162

def IsGeneratedOverNilpotent (G : Type*) [Group G] (s : ℕ) : Prop :=
  ∃ (K : Subgroup G) (S : Finset G), Group.IsNilpotent K ∧ S.card ≤ s ∧
    Subgroup.closure ((S : Set G) ∪ K) = ⊤

theorem isGeneratedOverNilpotent_of_centralizer {G Q : Type*} [Group G] [Finite G] [Group Q]
    {A D V C : Subgroup G} [A.Normal] [IsMulCommutative V] (hV : V = A ⊔ D)
    (hCD : C ≤ Subgroup.centralizer (D : Set G)) {r k : ℕ} (φ : C →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker = V.subgroupOf C)
    (hQ : IsGeneratedOverNilpotent Q r) (T : Finset G)
    (hT : Subgroup.closure ((T : Set G) ∪ C) = ⊤) (w : Fin k → G)
    (hw : Subgroup.normalClosure (Set.range w) = A) :
    IsGeneratedOverNilpotent G (r + T.card + k) := by
  classical
  obtain ⟨L, S, hL, hS, hgen⟩ := hQ
  have hVcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val ((isMulCommutative_iff (M := V)).mp inferInstance ⟨x, hx⟩ ⟨y, hy⟩)
  have hAV : A ≤ V := by
    rw [hV]
    exact le_sup_left
  have hDV : D ≤ V := by
    rw [hV]
    exact le_sup_right

  obtain ⟨H, hH, hmap⟩ := exists_nilpotent_lift φ hφ L
  let H' := H.map C.subtype
  have : Group.IsNilpotent H' :=
    Group.nilpotent_of_mulEquiv (H.equivMapOfInjective C.subtype Subtype.val_injective)
  have : IsMulCommutative D :=
    isMulCommutative_iff.mpr fun a b => Subtype.ext (hVcomm a (hDV a.2) b (hDV b.2))
  have hcomm (h : H') (d : D) : Commute (H'.subtype h) (D.subtype d) := by
    obtain ⟨_, ⟨h, -, rfl⟩⟩ := h
    exact (Subgroup.mem_centralizer_iff.mp (hCD h.2) d d.2).symm
  have hK : (H'.subtype.noncommCoprod D.subtype hcomm).range = H' ⊔ D := by
    rw [MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  have hKnil : Group.IsNilpotent (H' ⊔ D : Subgroup G) := by
    rw [← hK]
    exact Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _)

  let lift (q : Q) : C := (hφ q).choose
  let B := (S.image fun q => (lift q : G)) ∪ T ∪ Finset.univ.image w
  let X := Subgroup.closure ((B : Set G) ∪ (H' ⊔ D : Subgroup G))
  have hcard : B.card ≤ r + T.card + k := by
    calc
      B.card ≤ (S.image fun q => (lift q : G)).card + T.card + (Finset.univ.image w).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ r + T.card + k := by
        refine Nat.add_le_add (Nat.add_le_add_right (Finset.card_image_le.trans hS) _) ?_
        exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  have hBX {g : G} (hg : g ∈ B) : g ∈ X := Subgroup.subset_closure (Or.inl hg)
  have hKX : H' ⊔ D ≤ X := fun g hg => Subgroup.subset_closure (Or.inr hg)
  have hDX : D ≤ X := le_sup_right.trans hKX

  have hCX : C ≤ X ⊔ V := by
    have hmapX : (X.subgroupOf C).map φ = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro q (hq | hq)
      · refine ⟨lift q, Subgroup.mem_subgroupOf.mpr (hBX ?_), (hφ q).choose_spec⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
      · rw [← hmap] at hq
        obtain ⟨h, hh, rfl⟩ := hq
        have hh' : (h : G) ∈ H' := ⟨h, hh, rfl⟩
        exact ⟨h, Subgroup.mem_subgroupOf.mpr (hKX (Subgroup.mem_sup_left hh')), rfl⟩
    intro c hc
    obtain ⟨y, hy, hyc⟩ : φ ⟨c, hc⟩ ∈ (X.subgroupOf C).map φ := by
      rw [hmapX]
      exact Subgroup.mem_top _
    have hk : y⁻¹ * ⟨c, hc⟩ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hyc, inv_mul_cancel]
    rw [hker, Subgroup.mem_subgroupOf] at hk
    have hc' : c = (y : G) * ((y⁻¹ * ⟨c, hc⟩ : C) : G) := by
      simp
    rw [hc']
    exact Subgroup.mul_mem_sup (Subgroup.mem_subgroupOf.mp hy) hk

  have hXV : X ⊔ V = ⊤ := by
    rw [eq_top_iff, ← hT, Subgroup.closure_le]
    rintro g (hg | hg)
    · exact Subgroup.mem_sup_left (hBX (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
    · exact hCX hg
  have hXA : X ⊔ A = ⊤ := by
    rw [eq_top_iff, ← hXV, hV]
    exact sup_le le_sup_left (sup_le le_sup_right (hDX.trans le_sup_left))

  have hAX : A ≤ X := by
    rw [← hw, Subgroup.normalClosure, Subgroup.closure_le]
    intro g hg
    obtain ⟨_, ⟨i, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
    have hu : u ∈ X ⊔ A := by
      rw [hXA]
      exact Subgroup.mem_top u
    obtain ⟨x, hx, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    have hwA : w i ∈ A := by
      rw [← hw]
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    have hfix : a * w i * a⁻¹ = w i := by
      rw [hVcomm a (hAV ha) (w i) (hAV hwA), mul_inv_cancel_right]
    have hwX : w i ∈ X :=
      hBX (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [show x * a * w i * (x * a)⁻¹ = x * (a * w i * a⁻¹) * x⁻¹ by group, hfix]
    exact X.mul_mem (X.mul_mem hx hwX) (X.inv_mem hx)
  refine ⟨H' ⊔ D, B, hKnil, hcard, ?_⟩
  change X = ⊤
  rw [eq_top_iff, ← hXA]
  exact sup_le le_rfl hAX

end Erdos1162
end M593

section M600
namespace Erdos1162

universe u

local instance normalOfSubdirectCoordinateLabel {G : Type u} [Group G] (N : {K : Subgroup G // K.Normal}) :
    N.val.Normal := N.property

theorem subdirect_simple_coordinates {F I : Type u} [Group F] [Finite F]
    (S : I → Type u) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (hcenter : ∀ i, IsCenterless (S i))
    (p : ∀ i, F →* S i) (hinj : Function.Injective (fun x i => p i x))
    (hfull : ∀ i, Function.Surjective (p i) ∨ ∀ x, p i x = 1) :
    ∃ (J : Type u) (_ : Finite J) (j : J ↪ I), Nonempty (F ≃* (∀ k, S (j k))) := by
  classical
  let : Fintype {K : Subgroup F // K.Normal} := Fintype.ofFinite _
  let s : Finset {K : Subgroup F // K.Normal} := Finset.univ.filter
    fun K => ∃ i, Function.Surjective (p i) ∧ (p i).ker = K.val
  let idx (K : s) : I := ((Finset.mem_filter.mp K.property).2).choose
  have hidx (K : s) : Function.Surjective (p (idx K)) ∧ (p (idx K)).ker = K.val.val :=
    ((Finset.mem_filter.mp K.property).2).choose_spec
  have hidxinj : Function.Injective idx := by
    intro K L h
    exact Subtype.ext (Subtype.ext ((hidx K).2.symm.trans ((congrArg (fun i => (p i).ker) h).trans (hidx L).2)))
  let e (K : s) : (F ⧸ K.val.val) ≃* S (idx K) :=
    (QuotientGroup.quotientMulEquivOfEq (hidx K).2.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (p (idx K)) (hidx K).1)
  have hsimple : ∀ K ∈ s, IsSimpleGroup (F ⧸ K.val) :=
    fun K hK => (e ⟨K,hK⟩).isSimpleGroup
  have hZ : ∀ K ∈ s, IsCenterless (F ⧸ K.val) := by
    intro K hK
    refine isCenterless_iff.mpr fun x hx => ?_
    let f := e ⟨K,hK⟩
    apply f.injective
    rw [map_one]
    apply isCenterless_iff.mp (hcenter (idx ⟨K,hK⟩))
    intro y
    obtain ⟨z,rfl⟩ := f.surjective y
    exact (hx z).map f
  let ρ : F →* ((K : s) → F ⧸ K.val.val) :=
    MonoidHom.pi fun K : s => QuotientGroup.mk' K.val.val
  have : ∀ K : s, IsSimpleGroup (F ⧸ K.val.val) := fun K => hsimple K.val K.property
  have : ∀ K : s, IsCenterless (F ⧸ K.val.val) := fun K => hZ K.val K.property
  have hρsurj : Function.Surjective ρ :=
    pi_mk'_surjective (K := fun K : s => K.val.val) fun _ _ h => Subtype.ext (Subtype.ext h)
  have hρinj : Function.Injective ρ := by
    apply ρ.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    apply hinj
    funext i
    change p i x = p i 1
    rw [map_one]
    rcases hfull i with hi | htriv
    · let K : {N : Subgroup F // N.Normal} := ⟨(p i).ker,inferInstance⟩
      have hK : K ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,rfl⟩
      have h := congrFun (show ρ x = 1 from hx) ⟨K,hK⟩
      exact (QuotientGroup.eq_one_iff x).mp (show (x : F ⧸ (p i).ker) = 1 from h)
    · exact htriv x
  exact ⟨s,inferInstance,⟨idx,hidxinj⟩,⟨(MulEquiv.ofBijective ρ ⟨hρinj,hρsurj⟩).trans
    (MulEquiv.piCongrRight e)⟩⟩

theorem subdirect_simple_layer_rank_le {F I : Type u} [Group F] [Finite F] [Finite I]
    (S : I → Type u) [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)]
    (hcenter : ∀ i, IsCenterless (S i))
    (p : ∀ i, F →* S i) (hinj : Function.Injective (fun x i => p i x))
    (hfull : ∀ i, Function.Surjective (p i) ∨ ∀ x, p i x = 1)
    (B n : ℕ) (hcount : Nat.card I ≤ B*n) (hsize : ∀ i, Nat.card (S i) ≤ B) :
    Group.rank F ≤ 2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (n+2)+1) := by
  obtain ⟨J,hJ,j,⟨e⟩⟩ := subdirect_simple_coordinates S hcenter p hinj hfull
  let : Finite J := hJ
  let (i : I) : Group.IsPerfect (S i) := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := commutator (S i)) with h | h
    · exfalso
      obtain ⟨x,hx⟩ := exists_ne (1 : S i)
      exact hx (isCenterless_iff.mp (hcenter i) x fun y =>
        ((commutator_eq_bot_iff _).mp h).is_comm.comm x y)
    · exact ⟨h⟩
  exact bounded_perfect_layer_rank_le (fun k => S (j k)) e B n
    ((Nat.card_le_card_of_injective j j.injective).trans hcount) (fun k => hsize (j k))

end Erdos1162
end M600

section M603
namespace Erdos1162

theorem exists_soluble_core_of_bounded_tower {A : Type*} [Group A] [Finite A]
    (X Y : ℕ → Type*) [∀ d, Group (X d)] [∀ d, Group (Y d)] [∀ d, Finite (Y d)]
    (a : ∀ d, X d →* Y d) (s : ∀ d, Y d →* X (d+1))
    (e : A ≃* X 0) (B p : ℕ) (htop : Subsingleton (X B))
    (ha : ∀ d < B, Function.Surjective (a d)) (hs : ∀ d < B, Function.Surjective (s d))
    (hab : ∀ d < B, IsMulCommutative (a d).ker)
    (hr : ∀ d < B, Group.rank (s d).ker ≤ p) :
    ∃ (K : Subgroup A) (S : Finset A), Group.IsSolvable K ∧ S.card ≤ B*p ∧
      Subgroup.closure ((S : Set A) ∪ K) = ⊤ := by
  classical
  have gen (k : ℕ) (hk : k ≤ B) :
      ∃ (K : Subgroup (X (B-k))) (S : Finset (X (B-k))), Group.IsSolvable K ∧ S.card ≤ k*p ∧
        Subgroup.closure ((S : Set (X (B-k))) ∪ K) = ⊤ := by
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      let : Subsingleton (X B) := htop
      refine ⟨⊥,∅,inferInstance,by simp,?_⟩
      apply top_unique
      intro x _
      rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _
    | succ k ih =>
      let d := B-(k+1)
      have hd : B-k = d+1 := by dsimp [d]; omega
      have hdB : d < B := by dsimp [d]; omega
      have h := ih (by omega)
      rw [hd] at h
      obtain ⟨K,S,hK,hS,hgen⟩ := h
      let : Group.IsSolvable K := hK
      obtain ⟨L,T,hL,hT,hLT⟩ :=
        soluble_core_extension_of_kernel_rank (s d) (hs d hdB) K S hgen
      let : Group.IsSolvable L := hL
      let : IsMulCommutative (a d).ker := hab d hdB
      obtain ⟨M,V,hM,hV,hMV⟩ :=
        soluble_core_extension_of_commutative_kernel (a d) (ha d hdB) L T hLT
      exact ⟨M,V,hM,hV.trans (hT.trans ((Nat.add_le_add hS (hr d hdB)).trans_eq
        (Nat.succ_mul k p).symm)),hMV⟩
  have h := gen B le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨K,S,hK,hS,hgen⟩ := h
  let : Group.IsSolvable K := hK
  have hker : e.toMonoidHom.ker = ⊥ := e.toMonoidHom.ker_eq_bot_iff.mpr e.injective
  let : IsMulCommutative e.toMonoidHom.ker := by
    rw [hker]
    exact IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨M,T,hM,hT,hMT⟩ :=
    soluble_core_extension_of_commutative_kernel e.toMonoidHom e.surjective K S hgen
  exact ⟨M,T,hM,hT.trans hS,hMT⟩

end Erdos1162
end M603

section M617
open MulAction

namespace Erdos1162.BabaiOrbitals

variable {G X : Type*} [Group G] [MulAction G X]

abbrev orbital (G : Type*) [Group G] [MulAction G X] (a b : X) : X → X → Prop :=
  fun x y => color G x y = color G a b

def orbitalGraph (G : Type*) [Group G] [MulAction G X] (a b : X) (hab : a ≠ b) :
    SimpleGraph X where
  Adj x y := orbital G a b x y ∨ orbital G a b y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have h' := h.elim id id
    obtain ⟨g,hga,hgb⟩ := (color_eq_iff (G := G)).mp h'.symm
    exact hab ((MulAction.injective g) (hga.trans hgb.symm))⟩

theorem orbital_reverse_iff {a b x y : X} :
    orbital G a b y x ↔ orbital G b a x y := by
  rw [orbital,orbital,color_eq_iff,color_eq_iff]
  exact exists_congr fun _ => and_comm

theorem orbital_symmetric_or_disjoint (a b : X) :
    Std.Symm (orbital G a b) ∨ ∀ x y, orbital G a b x y → ¬ orbital G a b y x := by
  by_cases h : color G a b = color G b a
  · exact Or.inl ⟨fun _ _ hx => orbital_reverse_iff.mpr (hx.trans h)⟩
  · exact Or.inr fun _ _ hx hy => h (hx.symm.trans (orbital_reverse_iff.mp hy))

theorem orbitalGraph_adj_iff {a b : X} (hab : a ≠ b) (x y : X) :
    (orbitalGraph G a b hab).Adj x y ↔ orbital G a b x y ∨ orbital G a b y x := Iff.rfl

@[simp] theorem orbitalGraph_adj_smul {a b : X} (hab : a ≠ b) (g : G) (x y : X) :
    (orbitalGraph G a b hab).Adj (g • x) (g • y) ↔ (orbitalGraph G a b hab).Adj x y := by
  simp only [orbitalGraph_adj_iff,orbital,color_smul]

def orbitalGraphIso {a b : X} (hab : a ≠ b) (g : G) :
    orbitalGraph G a b hab ≃g orbitalGraph G a b hab where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := orbitalGraph_adj_smul hab g _ _

@[simp] theorem orbitalGraphIso_apply {a b : X} (hab : a ≠ b) (g : G) (x : X) :
    orbitalGraphIso hab g x = g • x := rfl

theorem orbitalGraph_move_edges {a b : X} (hab : a ≠ b) {x y u v : X}
    (hxy : (orbitalGraph G a b hab).Adj x y) (huv : (orbitalGraph G a b hab).Adj u v) :
    ∃ e : orbitalGraph G a b hab ≃g orbitalGraph G a b hab,
      (e x = u ∧ e y = v) ∨ (e x = v ∧ e y = u) := by
  suffices h : ∀ p q, (orbitalGraph G a b hab).Adj p q →
      ∃ g : G, (g • a = p ∧ g • b = q) ∨ (g • a = q ∧ g • b = p) by
    obtain ⟨g,hg⟩ := h x y hxy
    obtain ⟨k,hk⟩ := h u v huv
    refine ⟨orbitalGraphIso hab (k*g⁻¹),?_⟩
    rcases hg with ⟨hg₁,hg₂⟩ | ⟨hg₁,hg₂⟩ <;>
      rcases hk with ⟨hk₁,hk₂⟩ | ⟨hk₁,hk₂⟩ <;>
      simp only [orbitalGraphIso_apply,mul_smul,← hg₁,← hg₂,inv_smul_smul,hk₁,hk₂,
        true_and, true_or, or_true]
  intro p q hpq
  rcases hpq with h | h
  · obtain ⟨g,hg⟩ := (color_eq_iff (G := G)).mp h.symm
    exact ⟨g,Or.inl hg⟩
  · obtain ⟨g,hg⟩ := (color_eq_iff (G := G)).mp h.symm
    exact ⟨g,Or.inr hg⟩

theorem orbitalGraph_connected [IsPreprimitive G X] {a b : X} (hab : a ≠ b) :
    (orbitalGraph G a b hab).Connected := by
  let : Nonempty X := ⟨a⟩
  refine ⟨fun x y => (SimpleGraph.reachable_iff_reflTransGen _ _).mpr ?_⟩
  exact invariant_symmetric_connected (orbitalGraph G a b hab).symm
    (orbitalGraph_adj_smul hab) (Or.inl rfl) hab x y

theorem orbitalGraph_compl_connected [IsPreprimitive G X] {a b : X} (hab : a ≠ b)
    {x y : X} (hxy : (orbitalGraph G a b hab)ᶜ.Adj x y) :
    (orbitalGraph G a b hab)ᶜ.Connected := by
  let : Nonempty X := ⟨a⟩
  refine ⟨fun u v => (SimpleGraph.reachable_iff_reflTransGen _ _).mpr ?_⟩
  refine invariant_symmetric_connected (G := G) ((orbitalGraph G a b hab)ᶜ).symm ?_ hxy hxy.ne u v
  intro g u v
  simp only [SimpleGraph.compl_adj, orbitalGraph_adj_smul, (MulAction.injective g).ne_iff]

theorem outdegree_eq [IsPretransitive G X] (c : Color G X) (a b : X) :
    Nat.card {y : X // color G a y = c} = Nat.card {y : X // color G b y = c} := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G a b
  exact (card_subtype_smul g (fun y => by rw [color_smul])).symm

theorem indegree_eq [IsPretransitive G X] (c : Color G X) (a b : X) :
    Nat.card {x : X // color G x a = c} = Nat.card {x : X // color G x b = c} := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G a b
  exact (card_subtype_smul g (fun x => by rw [color_smul])).symm

theorem indegree_eq_outdegree [Finite X] [IsPretransitive G X] (c : Color G X) (a : X) :
    Nat.card {x : X // color G x a = c} = Nat.card {y : X // color G a y = c} := by
  classical
  let A := {p : X × X // color G p.1 p.2 = c}
  let L := {y : X // color G a y = c}
  let R := {x : X // color G x a = c}
  let l : A ≃ Σ x : X, {y : X // color G x y = c} :=
    { toFun := fun p => ⟨p.1.1,p.1.2,p.2⟩
      invFun := fun p => ⟨(p.1,p.2.1),p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let r : A ≃ Σ y : X, {x : X // color G x y = c} :=
    { toFun := fun p => ⟨p.1.2,p.1.1,p.2⟩
      invFun := fun p => ⟨(p.2.1,p.1),p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype X := Fintype.ofFinite X
  have hl : Nat.card A = Nat.card X * Nat.card L := by
    rw [Nat.card_congr l,Nat.card_sigma]
    simp only [outdegree_eq c _ a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    rfl
  have hr : Nat.card A = Nat.card X * Nat.card R := by
    rw [Nat.card_congr r,Nat.card_sigma]
    simp only [indegree_eq c _ a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    rfl
  let : Nonempty X := ⟨a⟩
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := X)) (hr.symm.trans hl)

theorem hammingDist_of_color_eq [Fintype X] [DecidableEq (Color G X)] {a b x y : X}
    (h : color G x y = color G a b) :
    hammingDist (color G x) (color G y) = hammingDist (color G a) (color G b) := by
  obtain ⟨g,rfl,rfl⟩ := (color_eq_iff (G := G)).mp h.symm
  have h := card_subtype_smul g (P := fun z => color G (g • a) z ≠ color G (g • b) z)
    (Q := fun z => color G a z ≠ color G b z) (fun z => by simp only [color_smul])
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,hammingDist] using h

end Erdos1162.BabaiOrbitals
end M617

section M619
open Finset SimpleGraph

namespace Erdos1162.BabaiSmallDiameter

variable {X : Type*}

theorem complement_twoStep_of_edge_orbit (G : SimpleGraph X) (hconn : Gᶜ.Connected)
    (hmove : ∀ a b x y, G.Adj a b → G.Adj x y →
      ∃ e : G ≃g G, (e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x)) :
    ∀ x y, G.Adj x y → ∃ z, Gᶜ.Adj x z ∧ Gᶜ.Adj z y := by
  classical
  intro x y hxy
  have hne : Gᶜ.dist x y ≠ 0 :=
    SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy.ne,hconn x y⟩
  have hone : Gᶜ.dist x y ≠ 1 := fun h =>
    ((SimpleGraph.compl_adj G x y).mp (SimpleGraph.dist_eq_one_iff_adj.mp h)).2 hxy
  obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist x y
  obtain ⟨a,c,b,hac,hcb,hab,habne⟩ := p.exists_adj_adj_not_adj_ne hp (by omega)
  have hab' : G.Adj a b := by
    by_contra hb
    exact hab ((SimpleGraph.compl_adj G a b).mpr ⟨habne,hb⟩)
  obtain ⟨e,he⟩ := hmove a b x y hab' hxy
  have hmap {u v : X} (h : Gᶜ.Adj u v) : Gᶜ.Adj (e u) (e v) := by
    obtain ⟨hn,ha⟩ := (SimpleGraph.compl_adj G u v).mp h
    exact (SimpleGraph.compl_adj G _ _).mpr ⟨fun h => hn (e.injective h),fun h => ha (e.map_adj_iff.mp h)⟩
  have h₁ := hmap hac
  have h₂ := hmap hcb
  refine ⟨e c,?_⟩
  rcases he with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact ⟨hx ▸ h₁,hy ▸ h₂⟩
  · exact ⟨hx ▸ h₂.symm,hy ▸ h₁.symm⟩

theorem card_le_closed_complement_sq [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (x : X) (k : ℕ) (hsize : ∀ z, (univ.filter fun u => ¬ G.Adj z u).card ≤ k)
    (hstep : ∀ u v, G.Adj u v → ∃ z, Gᶜ.Adj u z ∧ Gᶜ.Adj z v) :
    Fintype.card X ≤ k^2 := by
  classical
  let B (z : X) := univ.filter fun u => ¬G.Adj z u
  have hx : x ∈ B x := by simp [B]
  have hcover : univ ⊆ (B x).biUnion B := by
    intro y _
    by_cases hxy : G.Adj x y
    · obtain ⟨z,hxz,hzy⟩ := hstep x y hxy
      apply mem_biUnion.mpr
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,((SimpleGraph.compl_adj G x z).mp hxz).2⟩,
        mem_filter.mpr ⟨mem_univ _,((SimpleGraph.compl_adj G z y).mp hzy).2⟩⟩
    · exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  calc
    Fintype.card X = (univ : Finset X).card := card_univ.symm
    _ ≤ ((B x).biUnion B).card := card_le_card hcover
    _ ≤ (B x).card*k := card_biUnion_le_card_mul _ _ _ (fun z _ => hsize z)
    _ ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (hsize x)

def symmetrizedOrbital (R : X → X → Prop) (hirr : ∀ x, ¬ R x x) : SimpleGraph X where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => fun h => h.elim (hirr x) (hirr x)⟩

theorem valency_complement_budget [Fintype X] (R : X → X → Prop) [DecidableRel R]
    (hirr : ∀ x, ¬ R x x) (ρ : ℕ)
    (hIn : ∀ x, (univ.filter fun y => R y x).card = ρ)
    (hOut : ∀ x, (univ.filter fun y => R x y).card = ρ)
    (hOrientation : Std.Symm R ∨ ∀ x y, R x y → ¬R y x)
    (hMissing : ∃ x y, x ≠ y ∧ ¬ R x y)
    (hconn : symmetrizedOrbital R hirr ≠ ⊤ → (symmetrizedOrbital R hirr)ᶜ.Connected)
    (hmove : ∀ a b x y, (symmetrizedOrbital R hirr).Adj a b → (symmetrizedOrbital R hirr).Adj x y →
      ∃ e : symmetrizedOrbital R hirr ≃g symmetrizedOrbital R hirr,
        (e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x)) :
    Fintype.card X ≤ (Fintype.card X-ρ)^2 := by
  classical
  let G := symmetrizedOrbital R hirr
  let : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  let A (z : X) := univ.filter fun y => R y z
  let B (z : X) := univ.filter fun y => R z y
  obtain ⟨x,y,hxy,hmiss⟩ := hMissing
  by_cases hG : G = ⊤
  · have hanti : ∀ x y, R x y → ¬R y x := by
      rcases hOrientation with hs | ha
      · have he : G.Adj x y := by rw [hG]; exact (SimpleGraph.top_adj x y).mpr hxy
        exact (he.elim hmiss (fun h => hmiss (hs.symm _ _ h))).elim
      · exact ha
    have hd : Disjoint (A x) (B x) := Finset.disjoint_left.mpr fun u ha hb =>
      hanti u x (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hsub : A x ∪ B x ⊆ univ.erase x := by
      intro u hu
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro hux
      subst u
      exact (mem_union.mp hu).elim
        (fun hu => hirr x (mem_filter.mp hu).2)
        (fun hu => hirr x (mem_filter.mp hu).2)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd,card_erase_of_mem (mem_univ x),card_univ] at hc
    change (A x).card + (B x).card ≤ Fintype.card X-1 at hc
    have hk : 2*ρ ≤ Fintype.card X-1 := by
      simpa only [A,B,hIn,hOut,two_mul] using hc
    let n := Fintype.card X
    let k := n-ρ
    have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨x⟩
    have hnk : n ≤ 2*k-1 := by dsimp [k,n]; dsimp [n] at hn; omega
    have hkp : 1 ≤ k := by dsimp [k,n]; dsimp [n] at hn; omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change n ≤ k^2
    apply hnk.trans
    rw [hm, show 2*m.succ-1 = 2*m+1 by omega, Nat.succ_eq_add_one,pow_two]
    nlinarith only [Nat.zero_le (m*m)]
  · apply card_le_closed_complement_sq G x (Fintype.card X-ρ) _ (complement_twoStep_of_edge_orbit
      G (hconn hG) hmove)
    intro z
    let C := univ.filter fun u => ¬G.Adj z u
    have hd : Disjoint C (A z) := Finset.disjoint_left.mpr fun u hc ha =>
      (mem_filter.mp hc).2 (Or.inr (mem_filter.mp ha).2)
    have hc := card_le_card (subset_univ (C ∪ A z))
    rw [card_union_of_disjoint hd,card_univ,show (A z).card = ρ from hIn z] at hc
    change C.card ≤ Fintype.card X-ρ
    omega

theorem card_le_disparity_square_of_small_diameter {C : Type*} [Fintype X] [DecidableEq C]
    (f : X → X → C) (G : SimpleGraph X) (hconn : G.Connected)
    (ρ D : ℕ) (hρ : ∀ z c, (univ.filter (fun y => f y z = c)).card ≤ ρ)
    (hsize : Fintype.card X ≤ (Fintype.card X-ρ)^2)
    (hD : ∀ a b, G.Adj a b → hammingDist (f a) (f b) ≤ D)
    (hdiam : ∀ a b, G.dist a b ≤ 2) : Fintype.card X ≤ (2*D)^2 := by
  have hp (a b : X) : ∃ p : G.Walk a b, p.length ≤ 2 := by
    obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist a b
    exact ⟨p,hp.trans_le (hdiam a b)⟩
  let x := Classical.choice hconn.nonempty
  exact hsize.trans (Nat.pow_le_pow_left (BabaiDisparity.deficit_le_of_short_walks f ρ D 2 hρ hD hp x) 2)

end Erdos1162.BabaiSmallDiameter
end M619

section M623
open Finset MulAction Equiv

namespace Erdos1162

section Average

variable {H Y : Type*} [Group H] [Fintype H] [Fintype Y] [DecidableEq Y]
  [MulAction H Y] [IsPretransitive H Y]

omit [Fintype Y] in

theorem bochert_image_card (a : Y) (A : Finset Y) :
    (univ.filter fun h : H => h • a ∈ A).card =
      A.card * Nat.card (stabilizer H a) := by
  classical
  choose t ht using fun z : Y => exists_smul_eq H a z
  let e : {h : H // h • a ∈ A} ≃ A × stabilizer H a :=
    { toFun := fun h =>
        (⟨h.val • a, h.property⟩,
          ⟨(t (h.val • a))⁻¹ * h.val, by
            rw [mem_stabilizer_iff, mul_smul]
            calc
              _ = (t (h.val • a))⁻¹ • t (h.val • a) • a :=
                congrArg (fun z => (t (h.val • a))⁻¹ • z) (ht _).symm
              _ = a := inv_smul_smul _ _⟩)
      invFun := fun k =>
        ⟨t k.1.val * k.2.val, by
          rw [mul_smul, mem_stabilizer_iff.mp k.2.property, ht]
          exact k.1.property⟩
      left_inv := by
        intro h
        apply Subtype.ext
        change t (h.val • a) * ((t (h.val • a))⁻¹ * h.val) = h.val
        simp
      right_inv := by
        intro k
        have hk : (t k.1.val * k.2.val) • a = k.1.val := by
          rw [mul_smul, mem_stabilizer_iff.mp k.2.property, ht]
        apply Prod.ext
        · exact Subtype.ext hk
        · apply Subtype.ext
          change (t ((t k.1.val * k.2.val) • a))⁻¹ * (t k.1.val * k.2.val) = k.2.val
          rw [hk]
          simp }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := A), Fintype.card_coe]

theorem bochert_exists_small_overlap (A : Finset Y) (y : Y) (hA : A.card < Fintype.card Y) :
    ∃ h : H, h • y ∉ A ∧
      (A.filter fun a => h • a ∈ A).card * (Fintype.card Y - A.card) ≤ A.card ^ 2 := by
  classical
  let k := Nat.card (stabilizer H y)
  have hk : 0 < k := Nat.card_pos
  have hcard (a : Y) (B : Finset Y) :
      (univ.filter fun h : H => h • a ∈ B).card = B.card * k := by
    obtain ⟨h, hh⟩ := exists_smul_eq H a y
    rw [bochert_image_card a B, Nat.card_congr (stabilizerEquivStabilizer hh.symm).toEquiv]
  let good := univ.filter fun h : H => h • y ∉ A
  let cost (h : H) := (A.filter fun a => h • a ∈ A).card
  have hgood : good.card = (Fintype.card Y - A.card) * k := by
    simpa only [good, mem_compl, card_compl] using hcard y Aᶜ
  have hsum : ∑ h : H, cost h = A.card ^ 2 * k := by
    calc
      ∑ h : H, cost h = ∑ h : H, ∑ a ∈ A, if h • a ∈ A then 1 else 0 := by
        simp only [cost, sum_boole, Nat.cast_id]
      _ = ∑ a ∈ A, ∑ h : H, if h • a ∈ A then 1 else 0 := sum_comm
      _ = _ := by
        simp_rw [sum_boole, hcard]
        simp [pow_two, Nat.mul_assoc]
  have hhgood : good.Nonempty := card_pos.mp (hgood ▸ Nat.mul_pos (by omega) hk)
  obtain ⟨h, hh, hmin⟩ := exists_min_image good cost hhgood
  refine ⟨h, (mem_filter.mp hh).2, ?_⟩
  have hlower : good.card * cost h ≤ ∑ h' ∈ good, cost h' := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
      (sum_le_sum fun h' hh' => hmin h' hh' : (∑ _h' ∈ good, cost h) ≤ ∑ h' ∈ good, cost h')
  have hupper : ∑ h' ∈ good, cost h' ≤ ∑ h' : H, cost h' :=
    sum_le_sum_of_subset (subset_univ good)
  have hle := hlower.trans (hupper.trans_eq hsum)
  rw [hgood] at hle
  apply Nat.le_of_mul_le_mul_right _ hk
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hle

end Average

theorem bochert_motion_of_two_pretransitive {X : Type*} [Fintype X] [DecidableEq X]
    (J : Subgroup (Perm X)) (h₂ : IsMultiplyPretransitive J X 2)
    (hAlt : ¬ alternatingGroup X ≤ J) (g₀ : J) (hg₀ : g₀ ≠ 1) :
    Fintype.card X ≤ 10 * g₀.val.support.card := by
  classical
  let : Fintype J := Fintype.ofFinite J
  have hprim := isPreprimitive_of_is_two_pretransitive h₂
  let candidates := univ.filter fun g : J => g ≠ 1
  have hg₀mem : g₀ ∈ candidates := mem_filter.mpr ⟨mem_univ _, hg₀⟩
  obtain ⟨g, hgmem, hmin⟩ := exists_min_image candidates (fun g => g.val.support.card) ⟨g₀, hg₀mem⟩
  let p : Perm X := g.val
  let S := p.support
  let m := S.card
  suffices hn : Fintype.card X ≤ 10 * m from hn.trans (Nat.mul_le_mul_left _ (hmin g₀ hg₀mem))
  have hgne : g ≠ 1 := (mem_filter.mp hgmem).2
  have hpne : p ≠ 1 := fun he => hgne (Subtype.ext he)
  have hm2 : 2 ≤ m := Perm.two_le_card_support_of_ne_one hpne
  have hmne2 : m ≠ 2 := by
    intro he
    have htop := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim p
      (Perm.card_support_eq_two.mp he) g.property
    exact hAlt (htop ▸ le_top)
  have hmne3 : m ≠ 3 := fun he => hAlt
    (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
      (card_support_eq_three_iff.mp he) g.property)
  have hm : 4 ≤ m := by omega
  by_cases hsmall : m < Fintype.card X
  swap
  · omega
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
  let H := stabilizer J x
  let Y := SubMulAction.ofStabilizer J x
  let : Fintype H := Fintype.ofFinite H
  let : Fintype Y := Fintype.ofFinite Y
  let : IsMultiplyPretransitive J X 2 := h₂
  let : IsPretransitive J X := isPretransitive_of_is_two_pretransitive
  let : IsPretransitive H Y := is_one_pretransitive_iff.mp
    ((SubMulAction.ofStabilizer.isMultiplyPretransitive (G := J) (n := 1) (a := x)).mp h₂)
  let A : Finset Y := S.subtype fun w => w ∈ SubMulAction.ofStabilizer J x
  let y : Y := ⟨p x, Perm.mem_support.mp hx⟩
  have hA : A.card = m - 1 := by
    rw [Finset.card_subtype]
    simp only [SubMulAction.mem_ofStabilizer_iff]
    have hfilter : S.filter (fun w => w ≠ x) = S.erase x := by
      ext w
      simp [and_comm]
    rw [hfilter, Finset.card_erase_of_mem hx]
  have hY : Fintype.card Y = Fintype.card X - 1 := by
    simpa only [Nat.card_eq_fintype_card] using SubMulAction.nat_card_ofStabilizer_eq J x
  obtain ⟨h, hout, hbound⟩ := bochert_exists_small_overlap (H := H) A y (by omega)
  let c : Perm X := h.val.val
  let q : Perm X := c * p * c⁻¹
  have hfix : c x = x := mem_stabilizer_iff.mp h.property
  have hfixinv : c⁻¹ x = x := by
    simpa using congrArg (fun w => (c⁻¹ : Perm X) w) hfix.symm
  have hqx : q x = c (p x) := by simp [q, Perm.mul_apply, hfixinv]
  have hqxout : q x ∉ S := by
    rw [hqx]
    exact fun hmem => hout (Finset.mem_subtype.mpr hmem)
  have hq : q.support = S.map c.toEmbedding := Perm.support_conj
  have hxq : x ∈ q.support := by
    rw [hq]
    exact Finset.mem_map.mpr ⟨x, hx, hfix⟩
  let B := A.filter fun a => h • a ∈ A
  let i : Y ↪ X := (Function.Embedding.subtype _).trans c.toEmbedding
  have hmap : B.map i = (S ∩ q.support).erase x := by
    ext z
    constructor
    · rintro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨haA, hhaA⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_erase.mpr ⟨(h • a).property, Finset.mem_inter.mpr
        ⟨Finset.mem_subtype.mp hhaA,
          hq.symm ▸ Finset.mem_map.mpr ⟨a.val, Finset.mem_subtype.mp haA, rfl⟩⟩⟩
    · intro hz
      obtain ⟨hzx, hzI⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzS, hzq⟩ := Finset.mem_inter.mp hzI
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hq ▸ hzq)
      have hax : a ≠ x := fun he => hzx (he ▸ hfix)
      let u : Y := ⟨a, hax⟩
      exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr
        ⟨Finset.mem_subtype.mpr ha, Finset.mem_subtype.mpr hzS⟩, rfl⟩
  have hcard : (S ∩ q.support).card = B.card + 1 := by
    have he := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx, hxq⟩)] at he
    have hpos : 0 < (S ∩ q.support).card := card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxq⟩⟩
    omega
  let qJ : J := h.val * g * h.val⁻¹
  let u : J := (g * qJ) * (qJ * g)⁻¹
  have hu : u ≠ 1 := fun he =>
    perm_commutator_ne_one_of_maps_support_outside p q hx hqxout (congrArg Subtype.val he)
  have hlow : m ≤ u.val.support.card := hmin u (mem_filter.mpr ⟨mem_univ _, hu⟩)
  have hupper : u.val.support.card ≤ 3 * (S ∩ q.support).card :=
    perm_commutator_support_card_le_three_inter p q
  have h₁ : m ≤ 3 * (B.card + 1) := hcard ▸ hlow.trans hupper
  have h₂' : B.card * (Fintype.card X - m) ≤ (m - 1) ^ 2 := by
    have he : Fintype.card Y - A.card = Fintype.card X - m := by omega
    rw [he, hA] at hbound
    exact hbound
  exact bochert_degree_le_ten_mul_of_coefficient hm h₁ h₂'

theorem bochert_nat_card_motion_of_two_pretransitive {X : Type*} [Fintype X] [DecidableEq X]
    (J : Subgroup (Perm X)) (h₂ : IsMultiplyPretransitive J X 2)
    (hAlt : ¬ alternatingGroup X ≤ J) (g : J) (hg : g ≠ 1) :
    Nat.card X ≤ 10 * Nat.card {x : X // g • x ≠ x} := by
  classical
  let e : {x : X // g • x ≠ x} ≃ g.val.support :=
    Equiv.subtypeEquivRight fun _ => Perm.mem_support.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact bochert_motion_of_two_pretransitive J h₂ hAlt g hg

end Erdos1162
end M623

section M628
open Equiv Filter
open scoped BigOperators

namespace Erdos1162.PyberHighOrder

theorem high_order_alternating_perm {j : ℕ} (hj : 51 ≤ j) :
    ∃ g : Perm (Fin (2^j)), g ∈ alternatingGroup (Fin (2^j)) ∧ 2^(48*(j-50)) ≤ orderOf g := by
  obtain ⟨p,hi,hp,ho,hl,hs⟩ := pyber_exists_dyadic_primes hj
  obtain ⟨g,hg,hoG⟩ := exists_even_perm_order_eq_prod_of_odd_primes p hi hp ho hs
  refine ⟨g,hg,?_⟩
  rw [hoG]
  calc
    2^(48*(j-50)) = ∏ _ : Fin 48, 2^(j-50) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => hl i)

theorem high_order_alternating_perm_eventually :
    ∀ᶠ j : ℕ in atTop,
      ∃ g : Perm (Fin (2^j)), g ∈ alternatingGroup (Fin (2^j)) ∧ 2^(48*(j-50)) ≤ orderOf g := by
  filter_upwards [eventually_ge_atTop 51] with j hj
  exact high_order_alternating_perm hj

theorem high_order_alternating_perm_scaled {n : ℕ} (hn : 1300 ≤ Nat.log 2 n) :
    ∃ g : Perm (Fin (2^(Nat.log 2 n/4))),
      g ∈ alternatingGroup (Fin (2^(Nat.log 2 n/4))) ∧ n^10 < orderOf g := by
  let l := Nat.log 2 n
  let j := l/4
  have hl : 1300 ≤ l := hn
  have hj : 51 ≤ j := by dsimp [j]; omega
  obtain ⟨g,hg,ho⟩ := high_order_alternating_perm hj
  refine ⟨g,hg,?_⟩
  have hn₀ : n ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have h₁ : n^10 ≤ 2^((l+1)*10) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn₀ _
  have h₂ : (l+1)*10 < 48*(j-50) := by dsimp [j]; omega
  exact (h₁.trans_lt (Nat.pow_lt_pow_right (by decide) h₂)).trans_le ho

private theorem eventually_log_ge (L : ℕ) : ∀ᶠ n : ℕ in atTop, L ≤ Nat.log 2 n := by
  filter_upwards [eventually_ge_atTop (2^L : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem high_order_alternating_perm_scaled_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∃ g : Perm (Fin (2^(Nat.log 2 n/4))),
        g ∈ alternatingGroup (Fin (2^(Nat.log 2 n/4))) ∧ n^10 < orderOf g := by
  filter_upwards [eventually_log_ge 1300] with n hn
  exact high_order_alternating_perm_scaled hn

end Erdos1162.PyberHighOrder
end M628

section M647
open scoped BigOperators

namespace Erdos1162

variable {G : Type*} [Group G]

def intersectionSubgroup (H P : Subgroup G) (x : G) : Subgroup P :=
  H.comap ((MulAut.conj x).toMonoidHom.comp P.subtype)

theorem mem_intersectionSubgroup {H P : Subgroup G} {x : G} {l : P} :
    l ∈ intersectionSubgroup H P x ↔ x * l * x⁻¹ ∈ H :=
  Iff.rfl

theorem map_subtype_intersectionSubgroup (H P : Subgroup G) (x : G) :
    (intersectionSubgroup H P x).map P.subtype = P ⊓ H.map (MulAut.conj x⁻¹).toMonoidHom := by
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.2, x * l * x⁻¹, mem_intersectionSubgroup.mp hl, by group⟩
  · rintro ⟨hg, h, hh, rfl⟩
    exact ⟨⟨_, hg⟩, mem_intersectionSubgroup.mpr (by simpa [mul_assoc] using hh), rfl⟩

theorem intersectionSubgroup_eq_stabilizer (H P : Subgroup G) (x : G) :
    intersectionSubgroup H P x = MulAction.stabilizer P ((x⁻¹ : G) : G ⧸ H) := by
  ext l
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul,
    QuotientGroup.eq, mem_intersectionSubgroup, ← inv_mem_iff]
  simp [mul_assoc]

def intersectionSubgroupConj (H P : Subgroup G) (x : G) : intersectionSubgroup H P x →* H :=
  ((MulAut.conj x).toMonoidHom.comp P.subtype).subgroupComap H

@[simp]
theorem coe_intersectionSubgroupConj_apply {H P : Subgroup G} {x : G}
    (l : intersectionSubgroup H P x) : (intersectionSubgroupConj H P x l : G) = x * l * x⁻¹ :=
  rfl

section Coinduced

variable {k : Type*} {W : Type*} [CommRing k] [AddCommGroup W] [Module k W]

def twistedFibre (H P : Subgroup G) (x : G) (σ : Representation k H W) :
    Representation k (intersectionSubgroup H P x) W :=
  σ.comp (intersectionSubgroupConj H P x)

@[simp]
theorem twistedFibre_apply {H P : Subgroup G} {x : G} (σ : Representation k H W)
    (l : intersectionSubgroup H P x) :
    twistedFibre H P x σ l = σ (intersectionSubgroupConj H P x l) :=
  rfl

def mackeyCoordinate (H P : Subgroup G) (x : G) (σ : Representation k H W) :
    Representation.IntertwiningMap ((Representation.coind H.subtype σ).comp P.subtype)
      (Representation.coind (intersectionSubgroup H P x).subtype (twistedFibre H P x σ)) :=

  (LinearMap.codRestrict
      (Representation.coindV (intersectionSubgroup H P x).subtype (twistedFibre H P x σ))
      (LinearMap.funLeft k W (fun l : P => x * l) ∘ₗ (Representation.coindV H.subtype σ).subtype)
      fun f => (Representation.mem_coindV _ _ _).mpr fun u l => by
        change f.1 (x * (((u : P) * l : P) : G)) =
          σ (intersectionSubgroupConj H P x u) (f.1 (x * l))
        rw [← (Representation.mem_coindV _ _ _).mp f.2]
        simp only [Subgroup.coe_mul, Subgroup.coe_subtype, coe_intersectionSubgroupConj_apply]
        group).intertwiningMap_of_isIntertwiningMap _ _
    fun g f => Subtype.ext <| funext fun l => congrArg f.1 (mul_assoc x l g)

@[simp]
theorem mackeyCoordinate_apply {H P : Subgroup G} {x : G} {σ : Representation k H W}
    (f : Representation.coindV H.subtype σ) (l : P) :
    (mackeyCoordinate H P x σ f).1 l = f.1 (x * l) :=
  rfl

theorem mackeyCoordinate_injective (H P : Subgroup G) (σ : Representation k H W)
    {x : DoubleCoset.Quotient (H : Set G) (P : Set G) → G}
    (hx : ∀ Δ, DoubleCoset.mk H P (x Δ) = Δ) :
    Function.Injective fun f : Representation.coindV H.subtype σ =>
      fun Δ => mackeyCoordinate H P (x Δ) σ f := by
  intro f f' hff'
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨h, hh, l, hl, hg⟩ := DoubleCoset.eq.mp (hx (DoubleCoset.mk H P g))
  have hΔ : mackeyCoordinate H P (x (DoubleCoset.mk H P g)) σ f =
      mackeyCoordinate H P (x (DoubleCoset.mk H P g)) σ f' :=
    congrFun hff' (DoubleCoset.mk H P g)
  have hcoord := congrFun (Subtype.ext_iff.mp hΔ) ⟨l, hl⟩
  simp only [mackeyCoordinate_apply] at hcoord
  have hf := (Representation.mem_coindV _ _ _).mp f.2 ⟨h, hh⟩ (x (DoubleCoset.mk H P g) * l)
  have hf' := (Representation.mem_coindV _ _ _).mp f'.2 ⟨h, hh⟩ (x (DoubleCoset.mk H P g) * l)
  simp only [Subgroup.coe_subtype] at hf hf'
  rw [hg, mul_assoc, hf, hf', hcoord]

theorem eq_zero_of_forall_mackeyCoordinate_eq_zero (H P : Subgroup G) (σ : Representation k H W)
    {x : DoubleCoset.Quotient (H : Set G) (P : Set G) → G}
    (hx : ∀ Δ, DoubleCoset.mk H P (x Δ) = Δ) (f : Representation.coindV H.subtype σ)
    (hf : ∀ Δ, mackeyCoordinate H P (x Δ) σ f = 0) : f = 0 :=
  mackeyCoordinate_injective H P σ hx (funext fun Δ => (hf Δ).trans (map_zero _).symm)

end Coinduced

noncomputable def quotientIntersectionSubgroupEquivOrbit (H P : Subgroup G) (x : G) :
    P ⧸ intersectionSubgroup H P x ≃ MulAction.orbit P ((x⁻¹ : G) : G ⧸ H) :=
  (Subgroup.quotientEquivOfEq (intersectionSubgroup_eq_stabilizer H P x)).trans
    (MulAction.orbitEquivQuotientStabilizer P _).symm

theorem index_intersectionSubgroup (H P : Subgroup G) (x : G) :
    (intersectionSubgroup H P x).index = Nat.card (MulAction.orbit P ((x⁻¹ : G) : G ⧸ H)) :=
  Nat.card_congr (quotientIntersectionSubgroupEquivOrbit H P x)

theorem doubleCosetQuotientEquivOrbits_eq_of_mk_eq (H P : Subgroup G)
    {Δ : DoubleCoset.Quotient (H : Set G) (P : Set G)} {x : G} (hx : DoubleCoset.mk H P x = Δ) :
    doubleCosetQuotientEquivOrbits H P Δ = Quotient.mk'' ((x⁻¹ : G) : G ⧸ H) := by
  rw [← hx, doubleCosetQuotientEquivOrbits_mk]

theorem sum_index_intersectionSubgroup [Finite G] (H P : Subgroup G)
    [Fintype (DoubleCoset.Quotient (H : Set G) (P : Set G))]
    {x : DoubleCoset.Quotient (H : Set G) (P : Set G) → G}
    (hx : ∀ Δ, DoubleCoset.mk H P (x Δ) = Δ) :
    ∑ Δ, (intersectionSubgroup H P (x Δ)).index = H.index := by

  let overCoset : G ⧸ H → DoubleCoset.Quotient (H : Set G) (P : Set G) :=
    Quotient.lift (fun g : G => DoubleCoset.mk H P g⁻¹) fun g g' hgg' =>
      DoubleCoset.eq.mpr ⟨g'⁻¹ * g, by simpa using H.inv_mem (QuotientGroup.leftRel_apply.mp hgg'),
        1, P.one_mem, by group⟩

  have hfibre (Δ : DoubleCoset.Quotient (H : Set G) (P : Set G)) (c : G ⧸ H) :
      overCoset c = Δ ↔ c ∈ MulAction.orbit P (((x Δ)⁻¹ : G) : G ⧸ H) := by
    induction c using QuotientGroup.induction_on with | H g => ?_
    change DoubleCoset.mk H P g⁻¹ = Δ ↔ _
    conv_lhs => rw [← hx Δ, ← orbit_mk_inv_eq_iff, inv_inv]
    rw [Quotient.eq'', MulAction.orbitRel_apply]

  calc ∑ Δ, (intersectionSubgroup H P (x Δ)).index
      = ∑ Δ, Nat.card {c : G ⧸ H // overCoset c = Δ} := by
        refine Finset.sum_congr rfl fun Δ _ => ?_
        rw [index_intersectionSubgroup]
        exact (Nat.card_congr (Equiv.subtypeEquivRight (hfibre Δ))).symm
    _ = H.index := by
        rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv overCoset), Subgroup.index]

theorem exists_index_intersectionSubgroup_eq_pow [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) (H : Subgroup G) (x : G) :
    ∃ j, (intersectionSubgroup H S x).index = p ^ j ∧ H.index.factorization p ≤ j := by

  obtain ⟨n, hn⟩ := S.isPGroup'.exists_card_eq
  have hdvd : (intersectionSubgroup H S x).index ∣ p ^ n :=
    hn ▸ Subgroup.index_dvd_card _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  refine ⟨j, hj, ?_⟩

  have horbit : p ^ H.index.factorization p ∣ (intersectionSubgroup H S x).index := by
    rw [index_intersectionSubgroup]
    exact primePow_dvd_card_orbit_sylow S ((x⁻¹ : G) : G ⧸ H) (Nat.ordProj_dvd H.index p)
  rw [hj] at horbit
  exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp horbit

end Erdos1162
end M647

section M657
namespace Erdos1162

local instance normalOfLabel {G : Type*} [Group G]
    (N : {N : Subgroup G // N.Normal}) : N.val.Normal := N.property

section Subdirect

variable {I S : Type} [Finite I] [Group S]

def IsFullSubdirect (K : Subgroup (I → S)) : Prop :=
  ∀ i : I, Function.Surjective ((Pi.evalMonoidHom (fun _ : I => S) i).comp K.subtype)

private theorem subdirect_diagonal_description [IsSimpleGroup S] (hZ : IsCenterless S)
    (K : Subgroup (I → S)) (hK : IsFullSubdirect K) :
    ∃ (r : I → I) (a : I → MulAut S),
      (∀ z : I → S, z ∈ K ↔ ∀ i, z i = a i (z (r i))) ∧
        (∀ z : I → S, ∃ k ∈ K, ∀ i, k (r i) = z (r i)) := by
  classical
  let : Fintype I := Fintype.ofFinite _
  let p (i : I) := (Pi.evalMonoidHom (fun _ : I => S) i).comp K.subtype
  let label (i : I) : {N : Subgroup K // N.Normal} := ⟨(p i).ker,inferInstance⟩
  let labels := Finset.univ.image label
  have hrep (L : {N : Subgroup K // N.Normal}) (hL : L ∈ labels) :
      ∃ i, label i = L := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hL
    exact ⟨i,hi⟩
  let rep (L : labels) := (hrep L.val L.property).choose
  have hrep_eq (L : labels) : label (rep L) = L.val := (hrep L.val L.property).choose_spec
  let mk (i : I) : labels := ⟨label i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let r (i : I) := rep (mk i)
  have hr (i : I) : label (r i) = label i := hrep_eq (mk i)
  have hker (i : I) : (p (r i)).ker = (p i).ker := congrArg Subtype.val (hr i)
  let a (i : I) := (QuotientGroup.liftEquiv (p (r i)).ker (hK (r i)) rfl).symm.trans
    (QuotientGroup.liftEquiv (p (r i)).ker (hK i) (hker i))
  have hdiag (g : K) (i : I) : g.val i = a i (g.val (r i)) := by
    let e₁ := QuotientGroup.liftEquiv (p (r i)).ker (hK (r i)) rfl
    let e₂ := QuotientGroup.liftEquiv (p (r i)).ker (hK i) (hker i)
    have hr' : e₁ (g : K ⧸ (p (r i)).ker) = g.val (r i) := rfl
    change g.val i = e₂ (e₁.symm (g.val (r i)))
    rw [← hr',MulEquiv.symm_apply_apply]
    rfl
  let q (L : labels) : (K ⧸ L.val.val) ≃* S :=
    QuotientGroup.liftEquiv L.val.val (hK (rep L)) (congrArg Subtype.val (hrep_eq L)).symm
  have hind (z : I → S) : ∃ g : K, ∀ i, g.val (r i) = z (r i) := by
    let v (L : {N : Subgroup K // N.Normal}) : K ⧸ L.val :=
      if h : L ∈ labels then (q ⟨L,h⟩).symm (z (rep ⟨L,h⟩)) else 1
    have hs (L : {N : Subgroup K // N.Normal}) (hL : L ∈ labels) :
        IsSimpleGroup (K ⧸ L.val) := (q ⟨L,hL⟩).isSimpleGroup
    have hz (L : {N : Subgroup K // N.Normal}) (hL : L ∈ labels) :
        IsCenterless (K ⧸ L.val) := by
      let Q := q ⟨L,hL⟩
      refine isCenterless_iff.mpr fun x hx => ?_
      apply Q.injective
      rw [map_one]
      apply isCenterless_iff.mp hZ
      intro y
      obtain ⟨t,rfl⟩ := Q.surjective y
      show Q x * Q t = Q t * Q x
      rw [← map_mul,← map_mul,hx t]
    have : ∀ L : labels, IsSimpleGroup (K ⧸ L.1.1) := fun L => hs L.1 L.2
    have : ∀ L : labels, IsCenterless (K ⧸ L.1.1) := fun L => hz L.1 L.2
    obtain ⟨g,hg⟩ := pi_mk'_surjective (ι := labels) (K := fun L => L.1.1)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun L => v L.1)
    refine ⟨g,fun i => ?_⟩
    let L := mk i
    have he := congrArg (q L) (congrFun hg L)
    change g.val (r i) = q L (v L.val) at he
    simpa only [v,dite_eq_left L.property,MulEquiv.apply_symm_apply,L,r] using he
  refine ⟨r,a,fun z => ?_,fun z => ?_⟩
  · refine ⟨fun hz => hdiag ⟨z,hz⟩,?_⟩
    intro hz
    obtain ⟨g,hg⟩ := hind z
    have he : g.val = z := funext fun i => by rw [hdiag g i,hg i,← hz i]
    exact he ▸ g.property
  · obtain ⟨g,hg⟩ := hind z
    exact ⟨g.val,g.property,hg⟩

theorem full_subdirect_self_normalizing [IsSimpleGroup S] (hZ : IsCenterless S)
    (K : Subgroup (I → S)) (hK : IsFullSubdirect K) : Subgroup.normalizer K = K := by
  classical
  obtain ⟨r,a,hdiag,hind⟩ := subdirect_diagonal_description hZ K hK
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  obtain ⟨k,hk,he⟩ := hind g
  let d := g*k⁻¹
  have hd : d ∈ Subgroup.normalizer K := by
    change g*k⁻¹ ∈ Subgroup.normalizer (K : Set (I → S))
    exact (Subgroup.normalizer (K : Set (I → S))).mul_mem hg
      ((Subgroup.normalizer (K : Set (I → S))).inv_mem (Subgroup.le_normalizer hk))
  have hrep (i : I) : d (r i) = 1 := by
    change g (r i) * (k (r i))⁻¹ = 1
    rw [he i,mul_inv_cancel]
  have hcentral (i : I) (y : S) : d i*y = y*d i := by
    obtain ⟨t,ht⟩ := hK i y
    change t.val i = y at ht
    have hc : d*t.val*d⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hd) _ |>.mp t.property
    have he' := (hdiag _).mp hc i
    change d i*t.val i*(d i)⁻¹ = a i (d (r i)*t.val (r i)*(d (r i))⁻¹) at he'
    rw [hrep,inv_one,one_mul,mul_one,← (hdiag _).mp t.property i,ht] at he'
    exact (mul_inv_eq_iff_eq_mul.mp he')
  have hone : d = 1 := funext fun i => isCenterless_iff.mp hZ _ (hcentral i)
  have hgk : g = k := mul_inv_eq_one.mp hone
  exact hgk ▸ hk

theorem card_full_subdirect_le [Finite S] [IsSimpleGroup S] (hZ : IsCenterless S) :
    Nat.card {K : Subgroup (I → S) // IsFullSubdirect K} ≤
      (Nat.card I * Nat.card (MulAut S))^Nat.card I := by
  classical
  let X := {K : Subgroup (I → S) // IsFullSubdirect K}
  let choice (K : X) := subdirect_diagonal_description hZ K.val K.property
  let c (K : X) (i : I) := ((choice K).choose i,(choice K).choose_spec.choose i)
  have hi : Function.Injective c := by
    intro K L he
    apply Subtype.ext
    ext x
    have hm (N : X) : x ∈ N.val ↔ ∀ i, x i = (c N i).2 (x (c N i).1) :=
      (choice N).choose_spec.choose_spec.1 x
    rw [hm K,hm L,he]
  simpa only [Nat.card_fun,Nat.card_prod] using Nat.card_le_card_of_injective c hi

end Subdirect

end Erdos1162
end M657

section M675
open Equiv Equiv.Perm Pointwise

namespace Erdos1162

private def labelLinearSubgroup : Subgroup (Perm (Fin 8)) where
  carrier := {σ | ∃ L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2),
    ∀ v, σ • labelledAffineStructure v = labelledAffineStructure (L v)}
  one_mem' := ⟨1, fun v => by rw [one_smul]; rfl⟩
  mul_mem' := by
    rintro σ τ ⟨L, hL⟩ ⟨M, hM⟩
    exact ⟨L * M, fun v => by rw [mul_smul, hM, hL]; rfl⟩
  inv_mem' := by
    rintro σ ⟨L, hL⟩
    refine ⟨L⁻¹, fun v => ?_⟩
    rw [inv_smul_eq_iff, hL]
    exact congrArg labelledAffineStructure (L.apply_symm_apply v).symm

private theorem mem_labelLinearSubgroup {σ : Perm (Fin 8)} :
    σ ∈ labelLinearSubgroup ↔ ∃ L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ v, σ • labelledAffineStructure v = labelledAffineStructure (L v) :=
  Iff.rfl

private theorem linearEquiv_eq_of_smul_labelledAffineStructure {σ : Perm (Fin 8)}
    {L M : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)}
    (hL : ∀ v, σ • labelledAffineStructure v = labelledAffineStructure (L v))
    (hM : ∀ v, σ • labelledAffineStructure v = labelledAffineStructure (M v)) : L = M :=
  LinearEquiv.ext fun v => labelledAffineStructure_injective ((hL v).symm.trans (hM v))

private theorem mem_or_swap_mul_mem_labelLinearSubgroup (σ : Perm (Fin 8)) :
    σ ∈ labelLinearSubgroup ∨ swap 0 1 * σ ∈ labelLinearSubgroup := by
  have h₁ : swap 0 1 * finRotate 8 ∈ labelLinearSubgroup :=
    exists_linearEquiv_swap_mul_finRotate_smul_labelledAffineStructure
  have h₂ : finRotate 8 * swap 0 1 ∈ labelLinearSubgroup :=
    exists_linearEquiv_finRotate_mul_swap_smul_labelledAffineStructure
  have hclosure :
      Subgroup.closure ({finRotate 8, swap 0 (finRotate 8 0)} : Set (Perm (Fin 8))) = ⊤ :=
    closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0
  have hσ : σ ∈ Subgroup.closure ({finRotate 8, swap 0 1} : Set (Perm (Fin 8))) := by
    rw [show finRotate 8 (0 : Fin 8) = 1 by decide] at hclosure
    rw [hclosure]
    exact Subgroup.mem_top σ
  induction hσ using Subgroup.closure_induction_left with
  | one => exact Or.inl (one_mem _)
  | mul_left x hx y _ ih =>
    rcases hx with rfl | rfl
    · rcases ih with h | h
      · refine Or.inr ?_
        rw [← mul_assoc]
        exact mul_mem h₁ h
      · refine Or.inl ?_
        rw [show finRotate 8 * y = finRotate 8 * swap 0 1 * (swap 0 1 * y) by
          rw [mul_assoc, swap_mul_self_mul]]
        exact mul_mem h₂ h
    · rcases ih with h | h
      · refine Or.inr ?_
        rwa [swap_mul_self_mul]
      · exact Or.inl h
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with rfl | rfl
    · rcases ih with h | h
      · refine Or.inr ?_
        rw [← mul_assoc, show swap 0 1 * (finRotate 8)⁻¹ = (finRotate 8 * swap 0 1)⁻¹ by
          rw [mul_inv_rev, swap_inv]]
        exact mul_mem (inv_mem h₂) h
      · refine Or.inl ?_
        rw [show (finRotate 8)⁻¹ * y = (swap 0 1 * finRotate 8)⁻¹ * (swap 0 1 * y) by
          rw [mul_inv_rev, swap_inv, mul_assoc, swap_mul_self_mul]]
        exact mul_mem (inv_mem h₁) h
    · rw [swap_inv]
      rcases ih with h | h
      · refine Or.inr ?_
        rwa [swap_mul_self_mul]
      · exact Or.inl h

private theorem index_labelLinearSubgroup_le_two : labelLinearSubgroup.index ≤ 2 := by
  have hsurj : Function.Surjective fun b : Bool =>
      (QuotientGroup.mk (cond b (swap 0 1) 1) : Perm (Fin 8) ⧸ labelLinearSubgroup) := by
    intro q
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    rcases mem_or_swap_mul_mem_labelLinearSubgroup σ with h | h
    · exact ⟨false, QuotientGroup.eq.mpr (by simpa using h)⟩
    · exact ⟨true, QuotientGroup.eq.mpr (by simpa using h)⟩
  calc labelLinearSubgroup.index = Nat.card (Perm (Fin 8) ⧸ labelLinearSubgroup) :=
        Subgroup.index_eq_card _
    _ ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 := by simp

private theorem alternatingGroup_le_labelLinearSubgroup :
    alternatingGroup (Fin 8) ≤ labelLinearSubgroup :=
  alternatingGroup_le_of_index_le_two index_labelLinearSubgroup_le_two

private noncomputable def labelAction (σ : alternatingGroup (Fin 8)) :
    (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  Classical.choose (mem_labelLinearSubgroup.mp (alternatingGroup_le_labelLinearSubgroup σ.2))

private theorem smul_labelledAffineStructure_eq_labelAction (σ : alternatingGroup (Fin 8))
    (v : Fin 4 → ZMod 2) :
    (σ : Perm (Fin 8)) • labelledAffineStructure v = labelledAffineStructure (labelAction σ v) :=
  Classical.choose_spec
    (mem_labelLinearSubgroup.mp (alternatingGroup_le_labelLinearSubgroup σ.2)) v

private noncomputable def alternatingGroupLabelAction :
    alternatingGroup (Fin 8) →* ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) :=
  MonoidHom.mk' labelAction fun σ τ =>
    linearEquiv_eq_of_smul_labelledAffineStructure
      (smul_labelledAffineStructure_eq_labelAction (σ * τ)) fun v => by
        rw [Subgroup.coe_mul, mul_smul, smul_labelledAffineStructure_eq_labelAction τ,
          smul_labelledAffineStructure_eq_labelAction σ]
        rfl

private theorem alternatingGroupLabelAction_injective :
    Function.Injective alternatingGroupLabelAction := by
  have : IsSimpleGroup (alternatingGroup (Fin 8)) := alternatingGroup.isSimpleGroup (by simp)
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal alternatingGroupLabelAction.ker).resolve_right
    fun htop => ?_
  have hg : swap 0 1 * finRotate 8 ∈ alternatingGroup (Fin 8) := by
    rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_finRotate]
    decide
  have hker : alternatingGroupLabelAction ⟨_, hg⟩ = 1 := by
    rw [← MonoidHom.mem_ker, htop]
    exact Subgroup.mem_top _
  obtain ⟨v, hv⟩ := exists_swap_mul_finRotate_smul_labelledAffineStructure_ne
  apply hv
  rw [show swap 0 1 * finRotate 8 = ((⟨_, hg⟩ : alternatingGroup (Fin 8)) : Perm (Fin 8)) from rfl,
    smul_labelledAffineStructure_eq_labelAction]
  exact congrArg labelledAffineStructure (LinearEquiv.congr_fun hker v)

private theorem nat_card_alternatingGroup_fin_eight :
    Nat.card (alternatingGroup (Fin 8)) = 20160 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  rfl

private theorem nat_card_linearEquiv_fin_four_zmod_two :
    Nat.card ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) = 20160 := by
  rw [← Nat.card_congr (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin 4 → ZMod 2))).toEquiv]
  refine (Matrix.card_GL_field (𝔽 := ZMod 2) 4).trans ?_
  simp [Fin.prod_univ_four, ZMod.card]

private theorem alternatingGroupLabelAction_bijective :
    Function.Bijective alternatingGroupLabelAction := by
  have : Finite ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card_linearEquiv_fin_four_zmod_two]; decide)
  exact alternatingGroupLabelAction_injective.bijective_of_nat_card_le
    (by rw [nat_card_linearEquiv_fin_four_zmod_two, nat_card_alternatingGroup_fin_eight])

noncomputable def generalLinearGroupEquivAlternatingGroup :
    ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) ≃* alternatingGroup (Fin 8) :=
  (MulEquiv.ofBijective alternatingGroupLabelAction alternatingGroupLabelAction_bijective).symm

noncomputable def generalLinearGroupToPerm :
    ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) →* Perm (Fin 8) :=
  (alternatingGroup (Fin 8)).subtype.comp generalLinearGroupEquivAlternatingGroup.toMonoidHom

theorem generalLinearGroupToPerm_injective : Function.Injective generalLinearGroupToPerm :=
  Subtype.val_injective.comp generalLinearGroupEquivAlternatingGroup.injective

theorem range_generalLinearGroupToPerm :
    generalLinearGroupToPerm.range = alternatingGroup (Fin 8) := by
  ext σ
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨L, rfl⟩
    exact (generalLinearGroupEquivAlternatingGroup L).2
  · intro hσ
    exact ⟨generalLinearGroupEquivAlternatingGroup.symm ⟨σ, hσ⟩, by
      simp [generalLinearGroupToPerm]⟩

theorem exists_injective_monoidHom_generalLinearGroup_perm :
    ∃ ρ : ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) →* Equiv.Perm (Fin 8),
      Function.Injective ρ :=
  ⟨generalLinearGroupToPerm, generalLinearGroupToPerm_injective⟩

end Erdos1162
end M675

section M688
namespace Erdos1162

open Module

theorem natCard_finrank_eq_binaryRankCount {ι : Type*} [Fintype ι] (l : ℕ) :
    Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = l} =
      binaryRankCount (Fintype.card ι) l := by
  let e : (ι → ZMod 2) ≃ₗ[ZMod 2] (Fin (Fintype.card ι) → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin ι).symm
  exact Nat.card_congr ((Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun B =>
    Iff.of_eq (congrArg (· = l) (e.finrank_map_eq B).symm))

theorem sum_ite_finrank_eq_sum_range_of_finrank_le {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype (Submodule (ZMod 2) V)] {n : ℕ}
    (hn : ∀ U : Submodule (ZMod 2) V, finrank (ZMod 2) U ≤ n)
    (P : Submodule (ZMod 2) V → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ U : Submodule (ZMod 2) V, (if P U then g (finrank (ZMod 2) U) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.card {U : Submodule (ZMod 2) V // finrank (ZMod 2) U = k ∧ P U} : ℝ) * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun U : Submodule (ZMod 2) V => finrank (ZMod 2) U)
    (fun U _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hn U)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter,
    ← nsmul_eq_mul, ← Finset.sum_const]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U hU
  rw [(Finset.mem_filter.mp hU).2]

theorem sum_ite_finrank_eq_sum_range {R : ℕ} [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    (P : Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2), (if P U then g (finrank (ZMod 2) U) else 0) =
      ∑ k ∈ Finset.range (R + 1),
        (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
          finrank (ZMod 2) U = k ∧ P U} : ℝ) * g k :=
  sum_ite_finrank_eq_sum_range_of_finrank_le
    (fun U => (Submodule.finrank_le U).trans (finrank_fin_fun (ZMod 2)).le) P g

theorem sum_filter_finrank_eq_sum_range {R : ℕ}
    [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    (P : Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2) with P U, g (finrank (ZMod 2) U) =
      ∑ k ∈ Finset.range (R + 1),
        (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
          finrank (ZMod 2) U = k ∧ P U} : ℝ) * g k := by
  rw [Finset.sum_filter]
  exact sum_ite_finrank_eq_sum_range P g

end Erdos1162
end M688

section M738
open Function

namespace Erdos1162

local instance qmc_finite_monoidHom {J A : Type*} [MulOneClass J] [MulOneClass A] [Finite J]
    [Finite A] : Finite (J →* A) :=
  .of_injective _ DFunLike.coe_injective

local instance qmc_finite_orbitQuotientMap {J L : Type*} [Group J] [Group L] [Finite J] [Finite L] :
    Finite (OrbitQuotientMap J L) := by
  have (N : {N : Subgroup L // N.Normal}) :
      Finite (letI := N.2; {f : J →* L ⧸ N.1 // Surjective f}) := by
    have := N.2
    infer_instance
  infer_instance

private theorem card_multiplicative_zmod_two : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private theorem card_le_mul_card_of_fibre {A B : Type*} [Finite B] (F : A → B) (m : ℕ)
    (h : ∀ b, Nat.card {a // F a = b} ≤ m) : Nat.card A ≤ m * Nat.card B := by
  rcases finite_or_infinite A with hA | hA
  · 
    let number (b : B) (a : {a // F a = b}) : Fin m :=
      Fin.castLE (h b) (Finite.equivFin {a // F a = b} a)
    have hnumber : Injective fun x : Σ b, {a // F a = b} => (x.1, number x.1 x.2) := by
      rintro ⟨b, x⟩ ⟨b', y⟩ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, hb⟩ := hxy
      have hxy : x = y := (Finite.equivFin _).injective (Fin.castLE_injective (h b) hb)
      rw [hxy]
    calc
      Nat.card A = Nat.card (Σ b, {a // F a = b}) :=
        Nat.card_congr (Equiv.sigmaFiberEquiv F).symm
      _ ≤ Nat.card (B × Fin m) := Nat.card_le_card_of_injective _ hnumber
      _ = m * Nat.card B := by rw [Nat.card_prod, Nat.card_fin, mul_comm]
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private noncomputable def ofSurjective {J L M : Type*} [Group J] [Group L] [Group M]
    (φ : L →* M) (hφ : Surjective φ) (u : J →* M) (hu : Surjective u) : OrbitQuotientMap J L :=
  ⟨⟨φ.ker, inferInstance⟩,
    ⟨(QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom.comp u,
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective.comp hu⟩⟩

private def graph {J L : Type*} [Group J] [Group L] (x : OrbitQuotientMap J L) (j : J) (l : L) :
    Prop :=
  x.2.1 j = (l : L ⧸ x.1.1)

private theorem graph_ofSurjective {J L M : Type*} [Group J] [Group L] [Group M] (φ : L →* M)
    (hφ : Surjective φ) (u : J →* M) (hu : Surjective u) (j : J) (l : L) :
    graph (ofSurjective φ hφ u hu) j l ↔ u j = φ l := by
  change (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (u j) = (l : L ⧸ φ.ker) ↔ _
  rw [MulEquiv.symm_apply_eq]
  rfl

private theorem eq_of_ofSurjective_eq {J L M : Type*} [Group J] [Group L] [Group M]
    {φ : L →* M} {hφ : Surjective φ} {u u' : J →* M} {hu : Surjective u} {hu' : Surjective u'}
    (h : ofSurjective φ hφ u hu = ofSurjective φ hφ u' hu') : u = u' := by
  ext j
  obtain ⟨l, hl⟩ := hφ (u j)
  have hg := (graph_ofSurjective φ hφ u hu j l).mpr hl.symm
  rw [h, graph_ofSurjective] at hg
  exact hl.symm.trans hg.symm

private theorem ker_eq_of_ofSurjective_eq {J L M M' : Type*} [Group J] [Group L] [Group M]
    [Group M'] {φ : L →* M} {φ' : L →* M'} {hφ : Surjective φ} {hφ' : Surjective φ'}
    {u : J →* M} {u' : J →* M'} {hu : Surjective u} {hu' : Surjective u'}
    (h : ofSurjective φ hφ u hu = ofSurjective φ' hφ' u' hu') : φ.ker = φ'.ker :=
  congrArg (fun x : OrbitQuotientMap J L => x.1.1) h

theorem card_surjective_le_card_orbitQuotientMap {R P : Type*} [Group R] [Group P] [Finite R]
    {π : R →* P} (hπ : Surjective π) (J : Type*) [Group J] [Finite J] :
    Nat.card {f : J →* P // Surjective f} ≤ Nat.card (OrbitQuotientMap J R) :=
  Nat.card_le_card_of_injective (fun f => ofSurjective π hπ f.1 f.2)
    fun _ _ h => Subtype.ext (eq_of_ofSurjective_eq h)

private theorem exists_injective_zmod_two {K : Type*} [Group K] [Finite K]
    (h : Nat.card K ≤ 2) : ∃ ι : K →* (Multiplicative (ZMod 2)), Injective ι := by
  have h1 : 0 < Nat.card K := Nat.card_pos
  interval_cases hK : Nat.card K
  · have : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp hK.le
    exact ⟨1, injective_of_subsingleton _⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let e : K ≃* (Multiplicative (ZMod 2)) := mulEquivOfPrimeCardEq hK card_multiplicative_zmod_two
    exact ⟨e.toMonoidHom, e.injective⟩

private theorem card_lift_le {J A B : Type*} [Group J] [Group A] [Group B] [Finite J] [Finite A]
    (q : A →* B) (hc : q.ker ≤ Subgroup.center A) (h2 : Nat.card q.ker ≤ 2) (g : J →* B) :
    Nat.card {f : J →* A // q.comp f = g} ≤ Nat.card (J →* (Multiplicative (ZMod 2))) := by
  obtain ⟨ι, hι⟩ := exists_injective_zmod_two h2
  rcases isEmpty_or_nonempty {f : J →* A // q.comp f = g} with hempty | ⟨⟨f₀, hf₀⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  have hmem (f : {f : J →* A // q.comp f = g}) (j : J) : (f₀ j)⁻¹ * f.1 j ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hf₀,
      f.2, inv_mul_cancel]
  let difference (f : {f : J →* A // q.comp f = g}) : J →* q.ker :=
    MonoidHom.mk' (fun j => ⟨(f₀ j)⁻¹ * f.1 j, hmem f j⟩) fun j k => by
      apply Subtype.ext
      have hz := Subgroup.mem_center_iff.mp (hc (hmem f j)) (f₀ k)⁻¹
      simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
      calc
        (f₀ k)⁻¹ * (f₀ j)⁻¹ * (f.1 j * f.1 k) = (f₀ k)⁻¹ * ((f₀ j)⁻¹ * f.1 j) * f.1 k := by
          group
        _ = (f₀ j)⁻¹ * f.1 j * (f₀ k)⁻¹ * f.1 k := by rw [hz]
        _ = (f₀ j)⁻¹ * f.1 j * ((f₀ k)⁻¹ * f.1 k) := by group
  refine Nat.card_le_card_of_injective (fun f => ι.comp (difference f)) fun f f' h => ?_
  apply Subtype.ext
  ext j
  have hj : (f₀ j)⁻¹ * f.1 j = (f₀ j)⁻¹ * f'.1 j :=
    congrArg Subtype.val (hι (DFunLike.congr_fun h j))
  exact mul_left_cancel hj

private theorem p738_card_surjective_quotient_le {R P J : Type*} [Group R] [Group P] [Group J]
    [Finite R] [Finite J] {π : R →* P} (hπ : Surjective π) (hc : π.ker ≤ Subgroup.center R)
    (h2 : Nat.card π.ker ≤ 2) (N : Subgroup R) [N.Normal] :
    Nat.card {f : J →* R ⧸ N // Surjective f} ≤
      Nat.card (J →* (Multiplicative (ZMod 2))) * Nat.card (OrbitQuotientMap J P) := by
  have : Finite P := Finite.of_surjective π hπ
  have hS : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  let q : R ⧸ N →* P ⧸ N.map π := QuotientGroup.map N (N.map π) π (Subgroup.le_comap_map π N)
  have hq : Surjective q := by
    intro y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨r, rfl⟩ := hπ p
    exact ⟨r, rfl⟩
  have hker : q.ker ≤ π.ker.map (QuotientGroup.mk' N) := by
    intro z hz
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective z
    rw [MonoidHom.mem_ker, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hz
    obtain ⟨n, hn, hnr⟩ := Subgroup.mem_map.mp hz
    refine ⟨n⁻¹ * r, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hnr, inv_mul_cancel]
    · rw [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff n).mpr hn, inv_one, one_mul]
  have hqc : q.ker ≤ Subgroup.center (R ⧸ N) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := hker hz
    rw [Subgroup.mem_center_iff]
    intro w
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective w
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp (hc hk) r]
  have hq2 : Nat.card q.ker ≤ 2 :=
    (Subgroup.card_le_of_le hker).trans ((Nat.card_le_card_of_surjective _
      ((QuotientGroup.mk' N).subgroupMap_surjective π.ker)).trans h2)
  let reduce (f : {f : J →* R ⧸ N // Surjective f}) : {g : J →* P ⧸ N.map π // Surjective g} :=
    ⟨q.comp f.1, hq.comp f.2⟩
  have hfibre (g : {g : J →* P ⧸ N.map π // Surjective g}) :
      Nat.card {f // reduce f = g} ≤ Nat.card (J →* (Multiplicative (ZMod 2))) := by
    refine le_trans ?_ (card_lift_le q hqc hq2 g.1)
    refine Nat.card_le_card_of_injective
      (fun f => (⟨f.1.1, congrArg Subtype.val f.2⟩ : {f : J →* R ⧸ N // q.comp f = g.1}))
      fun f f' h => ?_
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  let embed (g : {g : J →* P ⧸ N.map π // Surjective g}) : OrbitQuotientMap J P :=
    ⟨⟨N.map π, hS⟩, g⟩
  have hembed : Injective embed := fun g g' h => eq_of_heq (Sigma.mk.inj h).2
  calc
    _ ≤ Nat.card (J →* (Multiplicative (ZMod 2))) * Nat.card {g : J →* P ⧸ N.map π // Surjective g} :=
      card_le_mul_card_of_fibre reduce _ hfibre
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective embed hembed)

private theorem eq_of_not_surjective_prod {J Q : Type*} [Group J] [Group Q] {g : J →* Q}
    (hg : Surjective g) {χ : J →* (Multiplicative (ZMod 2))} (h : ¬Surjective (g.prod χ)) {a b : J}
    (hab : g a = g b) : χ a = χ b := by
  by_contra hne
  apply h
  rintro ⟨y, c⟩
  obtain ⟨i, rfl⟩ := hg y
  have hk : χ (a⁻¹ * b) ≠ 1 := by
    rw [map_mul, map_inv, ne_eq, inv_mul_eq_one]
    exact hne
  have hgk : g (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
  by_cases hc : χ i = c
  · exact ⟨i, by rw [MonoidHom.prod_apply, hc]⟩
  · have hc' : ∀ u v w : (Multiplicative (ZMod 2)), u ≠ w → v ≠ 1 → u * v = w := by decide +kernel
    refine ⟨i * (a⁻¹ * b), Prod.ext ?_ ?_⟩
    · change g (i * (a⁻¹ * b)) = g i
      rw [map_mul, hgk, mul_one]
    · change χ (i * (a⁻¹ * b)) = c
      rw [map_mul]
      exact hc' _ _ _ hc hk

open Classical in

private noncomputable def extend {J P : Type*} [Group J] [Group P] (x : OrbitQuotientMap J P)
    (χ : J →* (Multiplicative (ZMod 2))) : OrbitQuotientMap J (P × (Multiplicative (ZMod 2))) × (P → (Multiplicative (ZMod 2))) :=
  letI := x.1.2
  if h : Surjective (x.2.1.prod χ) then
    (ofSurjective ((QuotientGroup.mk' x.1.1).prodMap (MonoidHom.id (Multiplicative (ZMod 2))))
      (fun y => by
        obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective x.1.1 y.1
        exact ⟨(p, y.2), Prod.ext hp rfl⟩)
      (x.2.1.prod χ) h, 1)
  else
    (ofSurjective ((QuotientGroup.mk' x.1.1).comp (MonoidHom.fst P (Multiplicative (ZMod 2))))
      (fun y => by
        obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective x.1.1 y
        exact ⟨(p, 1), hp⟩)
      x.2.1 x.2.2,
      fun p => χ (surjInv x.2.2 (p : P ⧸ x.1.1)))

private theorem extend_injective {J P : Type*} [Group J] [Group P] :
    Injective (fun x : OrbitQuotientMap J P × (J →* (Multiplicative (ZMod 2))) => extend x.1 x.2) := by
  rintro ⟨⟨⟨S, hS⟩, ⟨g, hg⟩⟩, χ⟩ ⟨⟨⟨S', hS'⟩, ⟨g', hg'⟩⟩, χ'⟩ h
  have hgen : (Multiplicative.ofAdd 1 : (Multiplicative (ZMod 2))) ≠ 1 := by decide +kernel
  simp only [extend] at h
  split_ifs at h with h₁ h₂ h₂
  · have hN := ker_eq_of_ofSurjective_eq (hu := h₁) (hu' := h₂) (Prod.ext_iff.mp h).1
    have hSS : S = S' := by
      ext p
      have hp := SetLike.ext_iff.mp hN (p, 1)
      simpa [QuotientGroup.eq_one_iff] using hp
    subst hSS
    have hu := eq_of_ofSurjective_eq (hu := h₁) (hu' := h₂) (Prod.ext_iff.mp h).1
    have hgg : g = g' := MonoidHom.ext fun j => (Prod.ext_iff.mp (DFunLike.congr_fun hu j)).1
    have hχ : χ = χ' := MonoidHom.ext fun j => (Prod.ext_iff.mp (DFunLike.congr_fun hu j)).2
    subst hgg hχ
    rfl
  · have hN := ker_eq_of_ofSurjective_eq (hu := h₁) (hu' := hg') (Prod.ext_iff.mp h).1
    have hp := SetLike.ext_iff.mp hN (1, Multiplicative.ofAdd 1)
    simp [hgen] at hp
  · have hN := ker_eq_of_ofSurjective_eq (hu := hg) (hu' := h₂) (Prod.ext_iff.mp h).1
    have hp := SetLike.ext_iff.mp hN (1, Multiplicative.ofAdd 1)
    simp [hgen] at hp
  · have hN := ker_eq_of_ofSurjective_eq (hu := hg) (hu' := hg') (Prod.ext_iff.mp h).1
    have hSS : S = S' := by
      ext p
      have hp := SetLike.ext_iff.mp hN (p, 1)
      simpa [QuotientGroup.eq_one_iff] using hp
    subst hSS
    have hgg : g = g' := eq_of_ofSurjective_eq (hu := hg) (hu' := hg') (Prod.ext_iff.mp h).1
    subst hgg
    have hf := (Prod.ext_iff.mp h).2
    have hχ : χ = χ' := by
      ext j
      obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (g j)
      have hs : g (surjInv hg (p : P ⧸ S)) = g j := (surjInv_eq hg _).trans hp
      calc
        χ j = χ (surjInv hg (p : P ⧸ S)) := (eq_of_not_surjective_prod hg h₁ hs).symm
        _ = χ' (surjInv hg (p : P ⧸ S)) := congrFun hf p
        _ = χ' j := eq_of_not_surjective_prod hg h₂ hs
    subst hχ
    rfl

private theorem card_monoidHom_mul_card_le {J P : Type*} [Group J] [Group P] [Finite J]
    [Finite P] : Nat.card (J →* (Multiplicative (ZMod 2))) * Nat.card (OrbitQuotientMap J P) ≤
      2 ^ Nat.card P * Nat.card (OrbitQuotientMap J (P × (Multiplicative (ZMod 2)))) := by
  have h := Nat.card_le_card_of_injective _ (extend_injective (J := J) (P := P))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, card_multiplicative_zmod_two] at h
  calc
    _ = Nat.card (OrbitQuotientMap J P) * Nat.card (J →* (Multiplicative (ZMod 2))) := mul_comm _ _
    _ ≤ Nat.card (OrbitQuotientMap J (P × (Multiplicative (ZMod 2)))) * 2 ^ Nat.card P := h
    _ = _ := mul_comm _ _

theorem card_orbitQuotientMap_le_of_ker_le_center {R P : Type*} [Group R] [Group P] [Finite R]
    {π : R →* P} (hπ : Surjective π) (hc : π.ker ≤ Subgroup.center R) (h2 : Nat.card π.ker ≤ 2)
    (J : Type*) [Group J] [Finite J] :
    Nat.card (OrbitQuotientMap J R) ≤
      Nat.card {N : Subgroup R // N.Normal} * (1 + 2 ^ Nat.card P) *
        Nat.card (OrbitQuotientMap J (P × Multiplicative (ZMod 2))) := by
  have : Finite P := Finite.of_surjective π hπ
  let := Fintype.ofFinite {N : Subgroup R // N.Normal}
  have (N : {N : Subgroup R // N.Normal}) :
      Finite (letI := N.2; {f : J →* R ⧸ N.1 // Surjective f}) := by
    have := N.2
    infer_instance
  calc
    Nat.card (OrbitQuotientMap J R) =
        ∑ N : {N : Subgroup R // N.Normal},
          (letI := N.2; Nat.card {f : J →* R ⧸ N.1 // Surjective f}) :=
      Nat.card_sigma
    _ ≤ ∑ _N : {N : Subgroup R // N.Normal},
          Nat.card (J →* (Multiplicative (ZMod 2))) * Nat.card (OrbitQuotientMap J P) :=
      Finset.sum_le_sum fun N _ => letI := N.2; p738_card_surjective_quotient_le hπ hc h2 N.1
    _ = Nat.card {N : Subgroup R // N.Normal} *
          (Nat.card (J →* (Multiplicative (ZMod 2))) * Nat.card (OrbitQuotientMap J P)) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card (α := {N : Subgroup R // N.Normal})]
    _ ≤ Nat.card {N : Subgroup R // N.Normal} *
          (2 ^ Nat.card P * Nat.card (OrbitQuotientMap J (P × (Multiplicative (ZMod 2))))) :=
      Nat.mul_le_mul_left _ card_monoidHom_mul_card_le
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact Nat.le_add_left _ _

end Erdos1162
end M738

noncomputable section M776
open Equiv
open scoped BigOperators

namespace Erdos1162.BinaryColouringWeight

def fixedCongr {X Y : Type*} (e : X ≃ Y) (f : X → X) (g : Y → Y)
    (he : ∀ x, e (f x) = g (e x)) : Fixed f ≃ Fixed g where
  toFun c := ⟨c.val ∘ e.symm, fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Function.comp_apply, ← he, Equiv.symm_apply_apply]
    exact c.property x⟩
  invFun c := ⟨c.val ∘ e, fun x => by
    simpa only [Function.comp_apply, he] using c.property (e x)⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    simp
  right_inv c := by
    apply Subtype.ext
    funext x
    simp

theorem mass_congr {G H X Y : Type*} (q : G ≃ H) (e : X ≃ Y)
    (ρ : G → Perm X) (τ : H → Perm Y)
    (he : ∀ g x, e (ρ g x) = τ (q g) (e x)) :
    mass ρ = mass τ :=
  Nat.card_congr (Equiv.sigmaCongr q fun g => fixedCongr e _ _ (he g))

theorem mass_le_of_embedding {G H X Y : Type*} [Finite H] [Finite Y]
    (q : G ↪ H) (e : X ≃ Y) (ρ : G → Perm X) (τ : H → Perm Y)
    (he : ∀ g x, e (ρ g x) = τ (q g) (e x)) :
    mass ρ ≤ mass τ :=
  Nat.card_le_card_of_injective _
    (Function.Embedding.sigmaMap q fun g => (fixedCongr e _ _ (he g)).toEmbedding).injective

abbrev Tree (d : ℕ) := IteratedWreathProduct Bit d
abbrev Leaves (d : ℕ) := Fin d → Bit

def treeAction (d : ℕ) : Tree d →* Perm (Leaves d) :=
  iteratedWreathToPermHom Bit d

theorem treeAction_injective (d : ℕ) : Function.Injective (treeAction d) :=
  iteratedWreathToPermHomInj Bit d

private theorem tree_mass_zero : mass (treeAction 0) = 2 := by
  let x₀ : Leaves 0 := fun i => Fin.elim0 i
  let e : (Σ g : Tree 0, Fixed (treeAction 0 g)) ≃ Bool := {
    toFun f := f.2.val x₀
    invFun b := ⟨PUnit.unit, ⟨fun _ => b, fun _ => rfl⟩⟩
    left_inv := by
      rintro ⟨g, c⟩
      cases g
      let c' : Fixed (treeAction 0 PUnit.unit) := ⟨fun _ => c.val x₀, fun _ => rfl⟩
      have hc : c' = c := by
        apply Subtype.ext
        funext x
        exact congrArg c.val (funext fun i => Fin.elim0 i)
      exact congrArg
        (fun f => (⟨PUnit.unit, f⟩ : Σ g : Tree 0, Fixed (treeAction 0 g))) hc
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card]; decide)

theorem tree_mass_succ (d : ℕ) :
    mass (treeAction (d+1)) =
      mass (treeAction d)^2 + Nat.card (Tree d) * mass (treeAction d) := by
  let : MulAction (Tree d) (Leaves d) := MulAction.compHom _ (treeAction d)
  let e := Fin.succFunEquiv Bit d
  calc
    _ = mass (RegularWreathProduct.toPerm (Tree d) Bit (Leaves d)) := by
      apply mass_congr (Equiv.refl _) e
      intro g x
      change e (e.symm (RegularWreathProduct.toPerm (Tree d) Bit (Leaves d) g (e x))) =
        RegularWreathProduct.toPerm (Tree d) Bit (Leaves d) g (e x)
      exact e.apply_symm_apply _
    _ = _ := wreath_mass

theorem tree_mass_and_order (d : ℕ) :
    3 * mass (treeAction d) ≤ 2 * 3^(2^d) ∧ 3 * Nat.card (Tree d) ≤ 3^(2^d) := by
  induction d with
  | zero =>
    rw [tree_mass_zero]
    simp [IteratedWreathProduct_zero]
  | succ d ih =>
    rw [show (2 : ℕ)^(d+1) = 2 * 2^d from pow_succ' _ _]
    constructor
    · rw [tree_mass_succ]
      exact mass_arithmetic_step ih.1 ih.2
    · change 3 * Nat.card (Tree d ≀ᵣ Bit) ≤ _
      rw [RegularWreathProduct.card, show Nat.card Bit = 2 from Nat.card_zmod 2]
      calc
        _ = 6 * Nat.card (Tree d)^2 := by ring
        _ ≤ 9 * Nat.card (Tree d)^2 := Nat.mul_le_mul_right _ (by decide)
        _ = (3 * Nat.card (Tree d)) * (3 * Nat.card (Tree d)) := by ring
        _ ≤ 3^(2^d) * 3^(2^d) := Nat.mul_le_mul ih.2 ih.2
        _ = _ := by rw [← pow_add]; congr 1; omega

theorem mass_pow_two_le {X : Type*} [Finite X] (P : Subgroup (Perm X))
    (hP : IsPGroup 2 P) (d : ℕ) (hX : Nat.card X = 2^d) :
    3 * mass (fun g : P => g.val) ≤ 2 * 3^(2^d) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : X ≃ Leaves d := (Finite.equivFinOfCardEq hX).trans
    (Finite.equivFinOfCardEq (by rw [Nat.card_fun, Nat.card_fin, show Nat.card Bit = 2 from Nat.card_zmod 2])).symm
  let f := e.symm.permCongrHom.toMonoidHom.comp (treeAction d)
  have hf : Function.Injective f :=
    e.symm.permCongrHom.injective.comp (treeAction_injective d)
  let E := MonoidHom.ofInjective hf
  let S : Sylow 2 (Perm X) := Sylow.ofCard f.range (by
    rw [← Nat.card_congr E.toEquiv, IteratedWreathProduct.card,
      show Nat.card Bit = 2 from Nat.card_zmod 2, Nat.card_perm, hX,
      ← Nat.multiplicity_eq_factorization Nat.prime_two, Nat.Prime.multiplicity_factorial_pow Nat.prime_two])
  obtain ⟨T, hT⟩ := hP.exists_le_sylow
  obtain ⟨p, hp⟩ := MulAction.exists_smul_eq (Perm X) T S
  have hmap : P.map (MulAut.conj p).toMonoidHom ≤ f.range := by
    change P.map (MulAut.conj p).toMonoidHom ≤ (S : Subgroup (Perm X))
    rw [← hp, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact Subgroup.map_mono hT
  let q₀ : P → f.range := fun g => ⟨MulAut.conj p g.val, hmap ⟨g.val, g.property, rfl⟩⟩
  have hq₀ : Function.Injective q₀ := by
    intro a b hab
    apply Subtype.ext
    exact (MulAut.conj p).injective (congrArg Subtype.val hab)
  let q : P ↪ Tree d := ⟨E.symm ∘ q₀, E.symm.injective.comp hq₀⟩
  let u : X ≃ Leaves d := p.trans e
  have hq (g : P) : f (q g) = MulAut.conj p g.val :=
    congrArg Subtype.val (E.apply_symm_apply (q₀ g))
  have hintertwine (g : P) (x : X) : u (g.val x) = treeAction d (q g) (u x) := by
    have h := congrArg (fun a : Perm X => e (a (p x))) (hq g)
    change e (e.symm (treeAction d (q g) (e (p x)))) = e ((MulAut.conj p g.val) (p x)) at h
    simpa only [u, Equiv.trans_apply, Equiv.apply_symm_apply, MulAut.conj_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h.symm
  exact (Nat.mul_le_mul_left 3 (mass_le_of_embedding q u _ _ hintertwine)).trans
    (tree_mass_and_order d).1

end Erdos1162.BinaryColouringWeight
end M776

section M816
namespace Erdos1162

variable {G Q : Type*} [Group G] [Group Q] [Finite G]

theorem card_full_image_subgroups_with_kernel_le_of_odd_ker (f : G →* Q) (hf : Function.Surjective f)
    (hQ : IsPGroup 2 Q) (hodd : Odd (Nat.card f.ker)) (P : Subgroup f.ker → Prop) :
    Nat.card {H : Subgroup G // H.map f = ⊤ ∧ P (H.subgroupOf f.ker)} ≤
      Nat.card {K // P K} * Nat.card f.ker := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd' : ¬ 2 ∣ Nat.card f.ker :=
    fun he => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr he)
  let F := {H : Subgroup G // H.map f = ⊤ ∧ P (H.subgroupOf f.ker)}
  have hchoose (H : {H : Subgroup G // H.map f = ⊤}) :
      ∃ S : Sylow 2 G, S.toSubgroup ≤ H.val ∧ S.toSubgroup.map f = ⊤ := by
    let P : Sylow 2 H.val := Classical.choice inferInstance
    let fH := f.domRestrict H.val
    have hfH : Function.Surjective fH := by
      apply MonoidHom.range_eq_top.mp
      change (f.domRestrict H.val).range = ⊤
      rw [MonoidHom.domRestrict_range]
      exact H.property
    let U := P.mapSurjective hfH
    have hP : P.toSubgroup.map fH = ⊤ := by
      change U.toSubgroup = ⊤
      exact U.maximal_isPGroup.eq_of_le (hQ.to_subgroup (⊤ : Subgroup Q)) le_top
    let T := P.toSubgroup.map H.val.subtype
    have hTmap : T.map f = ⊤ := by
      change (P.toSubgroup.map H.val.subtype).map f = ⊤
      rw [Subgroup.map_map]
      exact hP
    have hT : IsPGroup 2 T := P.isPGroup'.map H.val.subtype
    have hi : ¬ 2 ∣ T.index := by
      rw [index_eq_card_ker_of_binary_full_image f hf hodd' hT hTmap]
      exact hodd'
    exact ⟨hT.toSylow hi, Subgroup.map_subtype_le _, hTmap⟩
  let S (H : F) := (hchoose ⟨H.val, H.property.1⟩).choose
  let encode (H : F) : {K // P K} × Sylow 2 G := (⟨H.val.subgroupOf f.ker, H.property.2⟩, S H)
  let recover (x : {K // P K} × Sylow 2 G) := x.2.toSubgroup ⊔ x.1.val.map f.ker.subtype
  have hrecover (H : F) : recover (encode H) = H.val := by
    obtain ⟨hS, hmap⟩ := (hchoose ⟨H.val, H.property.1⟩).choose_spec
    change (S H).toSubgroup ⊔ (H.val.subgroupOf f.ker).map f.ker.subtype = H.val
    rw [Subgroup.subgroupOf_map_subtype]
    apply le_antisymm (sup_le hS inf_le_left)
    intro x hx
    have hm : f x ∈ (S H).toSubgroup.map f := by rw [hmap]; trivial
    obtain ⟨s, hs, he⟩ := hm
    have hdiff : s⁻¹ * x ∈ H.val ⊓ f.ker := by
      refine ⟨H.val.mul_mem (H.val.inv_mem (hS hs)) hx, ?_⟩
      change f (s⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    rw [← mul_inv_cancel_left s x]
    exact Subgroup.mul_mem_sup hs hdiff
  have hinj : Function.Injective encode := fun H K he =>
    Subtype.ext ((hrecover H).symm.trans ((congrArg recover he).trans (hrecover K)))
  let H₀ : {H : Subgroup G // H.map f = ⊤} := ⟨⊤, Subgroup.map_top_of_surjective _ hf⟩
  let S₀ := (hchoose H₀).choose
  let : Finite (Sylow 2 G) := S₀.finite_of_finiteIndex
  let : Finite (Subgroup f.ker) :=
    Finite.of_injective (fun K : Subgroup f.ker => (K : Set f.ker)) SetLike.coe_injective
  have hindex : S₀.toSubgroup.index = Nat.card f.ker :=
    index_eq_card_ker_of_binary_full_image f hf hodd' S₀.isPGroup' (hchoose H₀).choose_spec.2
  have hS : Nat.card (Sylow 2 G) ≤ Nat.card f.ker := by
    apply Nat.le_of_dvd Nat.card_pos
    exact hindex ▸ S₀.card_dvd_index
  calc
    Nat.card F ≤ Nat.card ({K // P K} × Sylow 2 G) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {K // P K} * Nat.card (Sylow 2 G) := Nat.card_prod _ _
    _ ≤ Nat.card {K // P K} * Nat.card f.ker := Nat.mul_le_mul_left _ hS

theorem card_fixed_image_subgroups_with_kernel_le_of_odd_ker (f : G →* Q)
    (hf : Function.Surjective f) (hodd : Odd (Nat.card f.ker))
    (T : Subgroup Q) (hT : IsPGroup 2 T) (P : Subgroup f.ker → Prop) :
    Nat.card {H : Subgroup G // H.map f = T ∧ P (H.subgroupOf f.ker)} ≤
      Nat.card {K // P K} * Nat.card f.ker := by
  classical
  let C := T.comap f
  let g : C →* T := (f.domRestrict C).codRestrict T (fun x => x.property)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hxC : x ∈ C := by
      change f x ∈ T
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxC⟩, Subtype.ext hx⟩
  have hkernel : g.ker.map C.subtype = f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
    · intro hx
      refine ⟨⟨x,f.ker_le_comap T hx⟩, ?_,rfl⟩
      exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx))
  let e : g.ker ≃* f.ker :=
    (g.ker.equivMapOfInjective C.subtype C.subtype_injective).trans
      (MulEquiv.subgroupCongr hkernel)
  have hker : Nat.card g.ker = Nat.card f.ker := Nat.card_congr e.toEquiv
  let F := {H : Subgroup G // H.map f = T ∧ P (H.subgroupOf f.ker)}
  let P' (K : Subgroup g.ker) := P (K.map e.toMonoidHom)
  have hle (H : F) : H.val ≤ C :=
    Subgroup.map_le_iff_le_comap.mp H.property.1.le
  have hrestricted (H : F) :
      ((H.val.subgroupOf C).subgroupOf g.ker).map e.toMonoidHom = H.val.subgroupOf f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have he : (((e.symm x).val : C) : G) = (x : G) :=
        congrArg Subtype.val (e.apply_symm_apply x)
      change (((e.symm x).val : C) : G) ∈ H.val
      rw [he]
      exact hx
  let encode (H : F) : {L : Subgroup C // L.map g = ⊤ ∧ P' (L.subgroupOf g.ker)} := by
    refine ⟨H.val.subgroupOf C, top_unique ?_, ?_⟩
    · intro y _
      have hy : y.val ∈ H.val.map f := H.property.1.symm ▸ y.property
      obtain ⟨x, hx, hfx⟩ := hy
      exact ⟨⟨x, hle H hx⟩, hx, Subtype.ext hfx⟩
    · change P (((H.val.subgroupOf C).subgroupOf g.ker).map e.toMonoidHom)
      rw [hrestricted]
      exact H.property.2
  have hinj : Function.Injective encode := by
    intro H K hHK
    apply Subtype.ext
    have he := congrArg (fun L : {L : Subgroup C // L.map g = ⊤ ∧
      P' (L.subgroupOf g.ker)} => L.val.map C.subtype) hHK
    change (H.val.subgroupOf C).map C.subtype = (K.val.subgroupOf C).map C.subtype at he
    simpa only [Subgroup.map_subgroupOf_eq_of_le (hle H),
      Subgroup.map_subgroupOf_eq_of_le (hle K)] using he
  have hsubgroups : Nat.card {K // P' K} ≤ Nat.card {K // P K} := by
    let p (K : {K // P' K}) : {K // P K} := ⟨K.val.map e.toMonoidHom, K.property⟩
    refine Nat.card_le_card_of_injective p ?_
    intro K L hKL
    apply Subtype.ext
    exact Subgroup.map_injective (f := e.toMonoidHom) e.injective (congrArg Subtype.val hKL)
  have hcount := card_full_image_subgroups_with_kernel_le_of_odd_ker g hg hT
    (hker.symm ▸ hodd) P'
  rw [hker] at hcount
  exact (Nat.card_le_card_of_injective encode hinj).trans
    (hcount.trans (Nat.mul_le_mul_right _ hsubgroups))

end Erdos1162
end M816

section M819
open Equiv Equiv.Perm MulAction

namespace Erdos1162

def pairPartitionLabel (x y : Fin 4) : Fin 3 :=
  ⟨(x.val ^^^ y.val) - 1, by
    have h : x.val ^^^ y.val < 4 := Nat.xor_lt_two_pow (n := 2) x.isLt y.isLt
    omega⟩

def quartetPairFun (g : Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  pairPartitionLabel (g 0) (g i.succ)

private theorem quartetPairFun_one : ∀ i : Fin 3, quartetPairFun 1 i = i := by decide

theorem quartetPairFun_mul_apply : ∀ (g h : Perm (Fin 4)) (i : Fin 3),
    quartetPairFun (g * h) i = quartetPairFun g (quartetPairFun h i) := by
  decide +kernel

theorem exists_quartetPairFun_eq : ∀ h : Perm (Fin 3), ∃ g : Perm (Fin 4),
    ∀ i, quartetPairFun g i = h i := by
  decide +kernel

def quartetPairingOnFour : Perm (Fin 4) →* Perm (Fin 3) where
  toFun g := {
    toFun := quartetPairFun g
    invFun := quartetPairFun g⁻¹
    left_inv i := by rw [← quartetPairFun_mul_apply, inv_mul_cancel, quartetPairFun_one]
    right_inv i := by rw [← quartetPairFun_mul_apply, mul_inv_cancel, quartetPairFun_one] }
  map_one' := by
    apply Equiv.ext
    exact quartetPairFun_one
  map_mul' g h := by
    apply Equiv.ext
    exact quartetPairFun_mul_apply g h

theorem quartetPairingOnFour_surjective : Function.Surjective quartetPairingOnFour := by
  intro h
  obtain ⟨g,hg⟩ := exists_quartetPairFun_eq h
  exact ⟨g, Equiv.ext hg⟩

private theorem quartet_pair_fun_fixed_cases : ∀ g : Perm (Fin 4),
    (∀ i, quartetPairFun g i = i) →
      g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
        g = swap 0 3 * swap 1 2 := by decide

private theorem quartet_double_swap_mem_kleinBlock {x y z t : Fin 4}
    (h : [x, y, z, t].Nodup) : swap x y * swap z t ∈ kleinBlock := by
  let g := swap x y * swap z t
  have hc : g.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup h
  have hA : g ∈ alternatingGroup (Fin 4) := by
    simp [mem_alternatingGroup, sign_of_cycleType, hc, ← Units.val_inj]
  exact ⟨⟨g, hA⟩, Subgroup.subset_closure hc, rfl⟩

theorem quartetPairingOnFour_ker : quartetPairingOnFour.ker = kleinBlock := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro g hg
    have he : ∀ i, quartetPairFun g i = i := fun i =>
      congrArg (fun p : Perm (Fin 3) => p i) (MonoidHom.mem_ker.mp hg)
    rcases quartet_pair_fun_fixed_cases g he with rfl | rfl | rfl | rfl
    · exact kleinBlock.one_mem
    · exact quartet_double_swap_mem_kleinBlock (by decide)
    · exact quartet_double_swap_mem_kleinBlock (by decide)
    · exact quartet_double_swap_mem_kleinBlock (by decide)
  · have h := quartetPairingOnFour.ker.card_eq_card_quotient_mul_card_subgroup
    let e := QuotientGroup.quotientKerEquivOfSurjective quartetPairingOnFour quartetPairingOnFour_surjective
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin, Nat.card_perm, Nat.card_fin] at h
    rw [show (4 : ℕ).factorial = 24 by decide, show (3 : ℕ).factorial = 6 by decide] at h
    rw [card_kleinBlock]
    omega

section PrimitiveQuartet

variable {X : Type} [Finite X] (D : Subgroup (Perm X)) (hsize : Nat.card X = 4)

noncomputable abbrev quartetRelabel : D →* Perm (Fin 4) :=
  (((Finite.equivFin X).trans (finCongr hsize)).permCongrHom.toMonoidHom).comp D.subtype

private theorem quartetRelabel_injective : Function.Injective (quartetRelabel D hsize) :=
  ((Finite.equivFin X).trans (finCongr hsize)).permCongrHom.injective.comp Subtype.val_injective

noncomputable def quartetPairing : D →* Perm (Fin 3) :=
  quartetPairingOnFour.comp (quartetRelabel D hsize)

noncomputable def quartetKernelToKlein : (quartetPairing D hsize).rangeRestrict.ker →* kleinBlock :=
  ((quartetRelabel D hsize).comp (quartetPairing D hsize).rangeRestrict.ker.subtype).codRestrict _
    (fun k => by
      rw [← quartetPairingOnFour_ker]
      change quartetPairingOnFour (quartetRelabel D hsize k.val) = 1
      exact congrArg Subtype.val k.property)

theorem quartetKernelToKlein_injective :
    Function.Injective (quartetKernelToKlein D hsize) :=
  fun _ _ h => Subtype.ext (quartetRelabel_injective D hsize (congrArg Subtype.val h))

private theorem quartet_pairing_range_card_dvd : Nat.card (quartetPairing D hsize).range ∣ 6 := by
  have h := (quartetPairing D hsize).range.card_subgroup_dvd_card
  rwa [Nat.card_perm, Nat.card_fin, show (3 : ℕ).factorial = 6 by decide] at h

private theorem quartet_pairing_card_mul :
    Nat.card D = Nat.card (quartetPairing D hsize).range *
      Nat.card (quartetPairing D hsize).rangeRestrict.ker := by
  let η := quartetPairing D hsize
  let φ := η.rangeRestrict
  let e := QuotientGroup.quotientKerEquivOfSurjective φ η.rangeRestrict_surjective
  have h := φ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr e.toEquiv] at h
  exact h

private theorem quartet_degree_dvd_order {G Y : Type} [Group G] [Finite G] [Finite Y]
    [MulAction G Y] [IsPretransitive G Y] (x : Y) : Nat.card Y ∣ Nat.card G := by
  have h := (stabilizer G x).card_eq_card_quotient_mul_card_subgroup
  rw [← Subgroup.index, index_stabilizer_of_transitive G x] at h
  exact ⟨Nat.card (stabilizer G x), h⟩

variable [IsPreprimitive D X]

theorem quartet_pairing_kernel_card : Nat.card (quartetPairing D hsize).rangeRestrict.ker = 4 := by
  classical
  let φ := (quartetPairing D hsize).rangeRestrict
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hE : Nat.card φ.ker ≠ 1 := by
    intro hk
    have h := quartet_degree_dvd_order (G := D) x
    rw [hsize, quartet_pairing_card_mul D hsize, hk, mul_one] at h
    exact (by decide : ¬ (4 : ℕ) ∣ 6) (h.trans (quartet_pairing_range_card_dvd D hsize))
  let : Nontrivial φ.ker := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_le_of_ne (Nat.succ_le_of_lt Nat.card_pos) (Ne.symm hE))
  obtain ⟨n,hn⟩ := exists_ne (1 : φ.ker)
  have hfix : MulAction.fixedPoints φ.ker X ≠ Set.univ := by
    intro he
    apply hn
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    have hz : z ∈ MulAction.fixedPoints φ.ker X := he.symm ▸ Set.mem_univ z
    exact MulAction.mem_fixedPoints.mp hz n
  let : IsPretransitive φ.ker X := IsQuasiPreprimitive.isPretransitive_of_normal hfix
  have hl := quartet_degree_dvd_order (G := φ.ker) x
  rw [hsize] at hl
  have hu := Nat.card_le_card_of_injective _ (quartetKernelToKlein_injective D hsize)
  rw [card_kleinBlock] at hu
  exact le_antisymm hu (Nat.le_of_dvd Nat.card_pos hl)

theorem quartetKernelToKlein_surjective : Function.Surjective (quartetKernelToKlein D hsize) := by
  let : Fintype (quartetPairing D hsize).rangeRestrict.ker := Fintype.ofFinite _
  let : Fintype kleinBlock := Fintype.ofFinite _
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨quartetKernelToKlein_injective D hsize, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        quartet_pairing_kernel_card D hsize, card_kleinBlock]⟩).2

noncomputable def quartetPairingKernelBinaryEquiv :
    (quartetPairing D hsize).rangeRestrict.ker ≃* Multiplicative (Fin 2 → ZMod 2) :=
  (MulEquiv.ofBijective (quartetKernelToKlein D hsize)
    ⟨quartetKernelToKlein_injective D hsize, quartetKernelToKlein_surjective D hsize⟩).trans
      kleinBlockBinaryEquiv

include hsize in
private theorem quartet_not_two_group : ¬ IsPGroup 2 D := by
  intro hD
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Group.IsNilpotent D := hD.isNilpotent
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let H := stabilizer D x
  have hmax : IsCoatom H := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := D) x
  let : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
    (Group.normalizerCondition_of_isNilpotent (G := D)) hmax
  have hbot : H = ⊥ := by
    apply bot_unique
    intro h hh
    change h = 1
    apply Subtype.ext
    apply Equiv.ext
    intro y
    change h • y = y
    obtain ⟨a,ha⟩ := MulAction.exists_smul_eq D x y
    have hz : a⁻¹*h*a ∈ H := by
      simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem h hh a⁻¹
    have hf : (a⁻¹*h*a) • x = x := hz
    rw [mul_smul, mul_smul, ha] at hf
    have he := congrArg (a • ·) hf
    simpa only [smul_inv_smul, ha] using he
  have hcard := H.card_mul_index
  rw [hbot, Subgroup.card_bot, one_mul] at hcard
  have hidx : H.index = 4 := (index_stabilizer_of_transitive D x).trans hsize
  rw [← hbot, hidx] at hcard
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [← hcard]; decide)
  let L := Subgroup.zpowers g
  have hL : Nat.card L = 2 := (Nat.card_zpowers g).trans hg
  have hlo : H < L := by
    rw [hbot]
    apply bot_lt_iff_ne_bot.mpr
    intro he
    rw [he, Subgroup.card_bot] at hL
    omega
  have htop := hmax.2 L hlo
  rw [htop, Subgroup.card_top] at hL
  omega

theorem quartet_pairing_range_three_dvd : 3 ∣ Nat.card (quartetPairing D hsize).range := by
  by_contra h
  have hd := quartet_pairing_range_card_dvd D hsize
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hcases : ∀ n : Fin 7, (n : ℕ) ∣ 6 → ¬ 3 ∣ (n : ℕ) →
      (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by decide
  have hc := hcases ⟨Nat.card (quartetPairing D hsize).range, Nat.lt_succ_of_le hle⟩ hd h
  change Nat.card (quartetPairing D hsize).range = 1 ∨
    Nat.card (quartetPairing D hsize).range = 2 at hc
  have hD := quartet_pairing_card_mul D hsize
  rw [quartet_pairing_kernel_card D hsize] at hD
  apply quartet_not_two_group D hsize
  rcases hc with hc | hc
  · exact IsPGroup.of_card (n := 2) (by rw [hD, hc]; decide)
  · exact IsPGroup.of_card (n := 3) (by rw [hD, hc]; decide)

end PrimitiveQuartet

end Erdos1162
end M819

section M845
open Filter

namespace Erdos1162

theorem eventually_mixedAbelian_orbit_budget :
    ∀ᶠ n : ℕ in atTop, ∀ a B : ℕ, B ≤ n → 16 * a + B ≤ 8 * n →
      let b := (n - 2 * a) / 3 + 1
      (n + 1) * 2 ^ n * n ^ (n - (n - B) / 4) * 2 ^ (24 * n) * n ^ (B * Nat.log 2 n) *
          ((a + 1) * 2 ^ ((a + 1) ^ 2 / 4)) * ((b + 1) * 3 ^ ((b + 1) ^ 2 / 4)) ≤
        2 ^ (40 * n) * n ^ (4 * n / 5) * 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_ge_atTop (2 ^ 20 : ℕ)] with n hn
  intro a B hBn hdef
  let b := (n - 2 * a) / 3 + 1
  let α := (a + 1) ^ 2 / 4
  let β := (b + 1) ^ 2 / 4
  let c := n - (n - B) / 4
  let m := Nat.log 2 n
  let q := 4 * n / 5
  let k := n / 4
  let w := (m + 1) ^ 2 * B
  change (n + 1) * 2 ^ n * n ^ c * 2 ^ (24 * n) * n ^ (B * m) *
    ((a + 1) * 2 ^ α) * ((b + 1) * 3 ^ β) ≤ 2 ^ (40 * n) * n ^ q * 2 ^ (k ^ 2)
  have hnc : c ≤ q + B := by dsimp [c, q]; omega
  have hcode : n ^ c * n ^ (B * m) ≤ n ^ q * 2 ^ w := calc
    _ = n ^ (c + B * m) := (pow_add ..).symm
    _ ≤ n ^ (q + B * (m + 1)) := Nat.pow_le_pow_right (by omega)
      (by nlinarith only [hnc])
    _ = n ^ q * n ^ (B * (m + 1)) := pow_add ..
    _ ≤ n ^ q * (2 ^ (m + 1)) ^ (B * (m + 1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _)
    _ = _ := by rw [← pow_mul]; dsimp [w]; congr 2; ring
  have hr := mixedOrbitRank_budget hdef
  change 1152 * (α + 2 * β) + n * B ≤ 72 * n ^ 2 + 768 * n + 2592 at hr
  have hw : 2000 * w ≤ n * B := by
    simpa only [w, m, Nat.mul_assoc] using Nat.mul_le_mul_right B (log_square_le_of_large hn)
  have hnk : n ≤ 4 * k + 3 := by dsimp [k]; omega
  have hexp : w + (α + 2 * β) ≤ k ^ 2 + 12 * n := by
    nlinarith only [hr, hw, Nat.pow_le_pow_left hnk 2,
      (show k ≤ n from Nat.div_le_self n 4), hn, Nat.zero_le w]
  have hn1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have ha1 : a + 1 ≤ 2 ^ n := (show a + 1 ≤ n + 1 by omega).trans hn1
  have hb1 : b + 1 ≤ 2 ^ n := (show b + 1 ≤ n + 1 by dsimp [b]; omega).trans hn1
  have hpows : 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ (24 * n) * 2 ^ w * 2 ^ α * (2 ^ 2) ^ β =
      2 ^ (28 * n + w + (α + 2 * β)) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  calc
    _ = ((n + 1) * (a + 1) * (b + 1)) * (2 ^ n * 2 ^ (24 * n)) *
        (n ^ c * n ^ (B * m)) * (2 ^ α * 3 ^ β) := by ring
    _ ≤ (2 ^ n * 2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ (24 * n)) *
        (n ^ q * 2 ^ w) * (2 ^ α * (2 ^ 2) ^ β) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul hn1 ha1) hb1)) hcode)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _))
    _ = n ^ q * (2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ (24 * n) * 2 ^ w * 2 ^ α * (2 ^ 2) ^ β) := by ring
    _ ≤ n ^ q * 2 ^ (40 * n + k ^ 2) := by
      rw [hpows]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add]; ring

end Erdos1162
end M845

section M915
open scoped MonoidAlgebra

namespace Erdos1162

theorem binary_generatedBy_half_of_fixedFree {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [NeZero (Nat.card G : ZMod 2)] (ρ : Representation (ZMod 2) G V) (g : G)
    (hfixed : ∀ v : V, ρ g v = v → v = 0) :
    GeneratedByAtMost ρ (Module.finrank (ZMod 2) V / 2) := by
  classical
  let k := ZMod 2
  let R := k[G]
  let W := ρ.asModule
  let d (S : Submodule R W) := Module.finrank k (S.restrictScalars k)
  let a := MonoidAlgebra.of k G g
  let b := MonoidAlgebra.of k G g⁻¹
  have hab (v : W) : b • (a • v) = v := by
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hfixed' (v : W) (h : a • v = v) : v = 0 := by
    have h' : ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv v)) = v := by
      rw [ρ.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply]
      exact h
    apply ρ.asModuleEquiv.injective
    rw [map_zero]
    apply hfixed
    simpa only [LinearEquiv.apply_symm_apply] using congrArg ρ.asModuleEquiv h'
  have hseed (S : Submodule R W) :
      ∃ s : Finset W, s.card ≤ d S / 2 ∧ Submodule.span R (s : Set W) = S := by
    induction hn : d S using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      by_cases hS : S = ⊥
      · subst S
        exact ⟨∅,by simp,by simp⟩
      obtain ⟨v,hvS,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
      let P : Submodule R W := Submodule.span R {v}
      have hvP : v ∈ P := Submodule.subset_span (Set.mem_singleton v)
      have hP : P ≤ S := Submodule.span_le.mpr (by simpa using hvS)
      have haP : a • v ∈ P := P.smul_mem a hvP
      have hav : a • v ≠ 0 := by
        intro ha
        have he := hab v
        rw [ha, smul_zero] at he
        exact hv he.symm
      let vs : Fin 2 → P.restrictScalars k := ![⟨a • v,haP⟩,⟨v,hvP⟩]
      have hli : LinearIndependent k vs := by
        rw [linearIndependent_fin2]
        change (⟨v,hvP⟩ : P.restrictScalars k) ≠ 0 ∧
          ∀ c : k, c • (⟨v,hvP⟩ : P.restrictScalars k) ≠ ⟨a • v,haP⟩
        refine ⟨fun h => hv (congrArg Subtype.val h),?_⟩
        intro c hc
        have he : c • v = a • v := congrArg Subtype.val hc
        have hc01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
        rcases hc01 c with rfl | rfl
        · exact hav (by simpa using he.symm)
        · exact hv (hfixed' v (by simpa using he.symm))
      have hdP : 2 ≤ d P := by simpa [d] using hli.fintype_card_le_finrank
      obtain ⟨Q,hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl P
      let T : Submodule R W := Q ⊓ S
      have hsup : P ⊔ T = S := by
        change P ⊔ Q ⊓ S = S
        rw [← sup_inf_assoc_of_le Q hP, hQ.sup_eq_top, top_inf_eq]
      have hinf : P ⊓ T = ⊥ := by
        change P ⊓ (Q ⊓ S) = ⊥
        rw [← inf_assoc, hQ.inf_eq_bot, bot_inf_eq]
      have hd : d S = d P + d T := by
        have h := (P.restrictScalars k).finrank_sup_add_finrank_inf_eq (T.restrictScalars k)
        rw [← Submodule.restrictScalars_sup, ← Submodule.restrictScalars_inf, hsup, hinf,
          Submodule.restrictScalars_bot, finrank_bot, add_zero] at h
        exact h
      obtain ⟨t,ht,htspan⟩ := ih (d T) (by omega) T rfl
      refine ⟨insert v t,(Finset.card_insert_le v t).trans (by omega),?_⟩
      rw [Finset.coe_insert, Submodule.span_insert, htspan, hsup]
  obtain ⟨s,hs,hspan⟩ := hseed ⊤
  have hdim : d ⊤ = Module.finrank k V := by
    change Module.finrank (ZMod 2) ↥((⊤ : Submodule R W).restrictScalars (ZMod 2)) = Module.finrank (ZMod 2) V
    rw [Submodule.restrictScalars_top, finrank_top]
    exact ρ.asModuleEquiv.finrank_eq
  apply GeneratedByAtMost.of_card_le (fun z : s => z.val)
  · rw [Fintype.card_coe]
    rw [hdim] at hs
    exact hs
  · rw [Subtype.range_coe_subtype]
    exact hspan

end Erdos1162
end M915

noncomputable section M921
open scoped BigOperators MonoidAlgebra

namespace Erdos1162

variable {O D I V : Type*} [Group O] [Finite O] [Group D] [Fintype I]
  [AddCommGroup V] [Module (ZMod 2) V]

private theorem cast_card_three_group_eq_one (hO : IsPGroup 3 O) : (Nat.card O : ZMod 2) = 1 := by
  obtain ⟨n,⟨k,hk⟩⟩ := hO.exists_card_dvd_pow
  have hthree : ((3 : ℕ) : ZMod 2) = 1 := by decide +kernel
  have hprod : (Nat.card O : ZMod 2)*(k : ZMod 2) = 1 := by
    rw [← Nat.cast_mul,← hk,Nat.cast_pow,hthree,one_pow]
  have hnonzero : (Nat.card O : ZMod 2) ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hprod
    exact zero_ne_one hprod
  exact (ZMod.natCast_ne_zero_iff_odd.mp hnonzero).natCast_zmod_two

theorem cubic_kernel_projectors_generatedBy_two
    (R : Representation (ZMod 2) O (I → V)) (ℓ : Representation (ZMod 2) D V)
    (c : I → O →* D) (hcoord : ∀ g v i, R g v i = ℓ (c i g) (v i))
    (hO : IsPGroup 3 O)
    (hkill : ∀ i j : I, (c i).ker ≠ (c j).ker → ∀ v : V,
      (∀ a : (c i).ker, ℓ (c j a.val) v = v) → v = 0)
    (hvec : ∀ i : I, ∃ v : V, ∀ z : V, z ≠ 0 → ∃ a : O, ℓ (c i a) v = z)
    (color : I → Fin 2)
    (hcolor : ∀ i j, (c i).ker = (c j).ker → color i = color j → i = j) :
    GeneratedByAtMost R 2 := by
  classical
  let (i : I) : Fintype (c i).ker := Fintype.ofFinite _
  choose v hv using hvec
  let seed (l : Fin 2) (i : I) : V := if color i = l then v i else 0
  let code (l : Fin 2) : R.asModule := R.asModuleEquiv.symm (seed l)
  let S : Submodule (ZMod 2)[O] R.asModule := Submodule.span _ (Set.range code)
  let M : Subrepresentation R := Subrepresentation.ofSubmodule' S
  have hseed (l : Fin 2) : seed l ∈ M.toSubmodule := by
    change code l ∈ S
    exact Submodule.subset_span ⟨l,rfl⟩
  let avg (i : I) (w : I → V) : I → V := ∑ g : (c i).ker, R g.val w
  have hproj (i j : I) (w : I → V) :
      avg i w j = if (c i).ker = (c j).ker then w j else 0 := by
    let K := (c i).ker
    change (∑ g : K, R g.val w) j = _
    simp only [Finset.sum_apply,hcoord]
    by_cases h : (c i).ker = (c j).ker
    · have hK : ∀ a : K, c j a.val = 1 := fun a =>
        MonoidHom.mem_ker.mp (h ▸ a.property)
      have hcard : (Fintype.card K : ZMod 2) = 1 := by
        rw [← Nat.card_eq_fintype_card]
        exact cast_card_three_group_eq_one (hO.to_subgroup K)
      simp only [h,ite_true,hK,map_one,Module.End.one_apply,Finset.sum_const,
        Finset.card_univ,← Nat.cast_smul_eq_nsmul (ZMod 2),hcard,one_smul]
    · rw [ite_eq_right h]
      refine hkill i j h _ (fun a => ?_)
      rw [map_sum]
      calc
        (∑ b : K, ℓ (c j a.val) (ℓ (c j b.val) (w j))) =
            ∑ b : K, ℓ (c j ((a*b : K).val)) (w j) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Subgroup.coe_mul,map_mul,map_mul]
          rfl
        _ = ∑ b : K, ℓ (c j b.val) (w j) :=
          Equiv.sum_comp (Equiv.mulLeft a) (fun b : K => ℓ (c j b.val) (w j))
  have hsingle_seed (i : I) : Pi.single i (v i) ∈ M.toSubmodule := by
    have hm : avg i (seed (color i)) ∈ M.toSubmodule :=
      Submodule.sum_mem _ fun a _ => M.apply_mem_toSubmodule a.val (hseed (color i))
    have he : avg i (seed (color i)) = Pi.single i (v i) := by
      funext j
      rw [hproj]
      by_cases hij : j = i
      · subst j
        simp [seed]
      · rw [Pi.single_eq_of_ne hij]
        by_cases hk : (c i).ker = (c j).ker
        · have hc : color j ≠ color i := fun he => hij (hcolor j i hk.symm he)
          simp [hk,seed,hc]
        · simp [hk]
    rwa [he] at hm
  have hsingle (i : I) (z : V) : Pi.single i z ∈ M.toSubmodule := by
    by_cases hz : z = 0
    · rw [hz,Pi.single_zero]
      exact Submodule.zero_mem _
    · obtain ⟨g,hg⟩ := hv i z hz
      have he : R g (Pi.single i (v i)) = Pi.single i z := by
        funext j
        rw [hcoord]
        by_cases hj : j = i
        · subst j
          simpa only [Pi.single_eq_same] using hg
        · rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]
      exact he ▸ M.apply_mem_toSubmodule g (hsingle_seed i)
  refine ⟨code,top_unique ?_⟩
  intro z _
  change R.asModuleEquiv z ∈ M.toSubmodule
  rw [← Finset.univ_sum_single (R.asModuleEquiv z)]
  exact Submodule.sum_mem _ fun i _ => hsingle i (R.asModuleEquiv z i)

theorem cubic_kernel_projectors_uniform_two
    (R : Representation (ZMod 2) O (I → V)) (ℓ : Representation (ZMod 2) D V)
    (c : I → O →* D) (hcoord : ∀ g v i, R g v i = ℓ (c i g) (v i))
    (hO : IsPGroup 3 O)
    (hkill : ∀ i j : I, (c i).ker ≠ (c j).ker → ∀ v : V,
      (∀ a : (c i).ker, ℓ (c j a.val) v = v) → v = 0)
    (hvec : ∀ i : I, ∃ v : V, ∀ z : V, z ≠ 0 → ∃ a : O, ℓ (c i a) v = z)
    (color : I → Fin 2)
    (hcolor : ∀ i j, (c i).ker = (c j).ker → color i = color j → i = j) :
    SubrepresentationsGeneratedByAtMost R 2 := by
  let : NeZero (Nat.card O : ZMod 2) := ⟨by rw [cast_card_three_group_eq_one hO]; exact one_ne_zero⟩
  exact GeneratedByAtMost.subrepresentations_of_natCard_ne_zero R
    (cubic_kernel_projectors_generatedBy_two R ℓ c hcoord hO hkill hvec color hcolor)

end Erdos1162
end M921

section M925
open scoped BigOperators

namespace Erdos1162

private theorem eq_three_of_three_power {m : ℕ} (h₀ : 1 < m) (h₁ : m < 9)
    (h : ∃ n : ℕ, m = 3^n) : m = 3 := by
  obtain ⟨n,rfl⟩ := h
  cases n with
  | zero => simp at h₀
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have h₂ := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ n.succ.succ by omega)
      omega

variable {G I : Type*} [Group G] [Finite G] [Finite I] [MulAction G I]

theorem sylow_three_orbit_card_of_card_six [MulAction.IsPretransitive G I]
    (P : Sylow 3 G) (hI : Nat.card I = 6) (i : I) : Nat.card (MulAction.orbit P i) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3^1 ∣ Nat.card I := hI ▸ (by decide : 3^1 ∣ 6)
  have hlo := prime_pow_le_card_orbit_of_sylow P hd i
  have hhi : Nat.card (MulAction.orbit P i) ≤ Nat.card I :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact eq_three_of_three_power (by omega) (by omega) (P.isPGroup'.card_orbit i)

theorem sylow_three_orbit_count_of_card_six [MulAction.IsPretransitive G I]
    (P : Sylow 3 G) (hI : Nat.card I = 6) : Nat.card (MulAction.orbitRel.Quotient P I) = 2 := by
  classical
  let O := MulAction.orbitRel.Quotient P I
  let : Fintype O := Fintype.ofFinite O
  have h : 6 = Nat.card O * 3 := by
    calc
      6 = Nat.card I := hI.symm
      _ = Nat.card (Σ o : O, MulAction.orbit P o.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbits P I)
      _ = ∑ o : O, Nat.card (MulAction.orbit P o.out) := Nat.card_sigma
      _ = Nat.card O * 3 := by
        simp only [sylow_three_orbit_card_of_card_six P hI,Finset.sum_const,Finset.card_univ,
          Nat.nsmul_eq_mul,Fintype.card_eq_nat_card]
  change Nat.card O = 2
  omega

private theorem exists_moving_both {P X : Type*} [Group P] [MulAction P X]
    {x y : X} (h₀ : ∃ a : P, a • x ≠ x) (h₁ : ∃ b : P, b • y ≠ y) :
    ∃ a : P, a • x ≠ x ∧ a • y ≠ y := by
  obtain ⟨a,ha⟩ := h₀
  obtain ⟨b,hb⟩ := h₁
  by_cases hay : a • y = y
  · by_cases hbx : b • x = x
    · refine ⟨a*b,?_,?_⟩
      · simpa only [mul_smul,hbx] using ha
      · intro h
        apply hb
        apply smul_left_cancel a
        rw [← mul_smul,h,hay]
    · exact ⟨b,hbx,hb⟩
  · exact ⟨a,ha,hay⟩

omit [Finite G] in
private theorem exists_moving_point (P : Sylow 3 G) (x : I)
    (hcard : Nat.card (MulAction.orbit P x) = 3) : ∃ a : P, a • x ≠ x := by
  let : Nontrivial (MulAction.orbit P x) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]
    decide)
  let x₀ : MulAction.orbit P x := ⟨x,MulAction.mem_orbit_self x⟩
  obtain ⟨y,hy⟩ := exists_ne x₀
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp y.property
  exact ⟨a,fun h => hy (Subtype.ext (ha.symm.trans h))⟩

private theorem exists_power_smul_eq (P : Sylow 3 G) (a : P) (x : I)
    (hcard : Nat.card (MulAction.orbit P x) = 3) (ha : a • x ≠ x)
    {y : I} (hy : y ∈ MulAction.orbit P x) : ∃ n : ℕ, a^n • x = y := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Z := Subgroup.zpowers a
  let f : MulAction.orbit Z x → MulAction.orbit P x := fun z => ⟨z.val,by
    obtain ⟨v,hv⟩ := MulAction.mem_orbit_iff.mp z.property
    exact ⟨v.val,hv⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : MulAction.orbit P x => z.val) h)
  have hbound := Nat.card_le_card_of_injective f hf
  let x₀ : MulAction.orbit Z x := ⟨x,MulAction.mem_orbit_self x⟩
  let x₁ : MulAction.orbit Z x := ⟨a • x,⟨⟨a,Subgroup.mem_zpowers a⟩,rfl⟩⟩
  let : Nontrivial (MulAction.orbit Z x) := ⟨⟨x₁,x₀,fun h => ha (congrArg Subtype.val h)⟩⟩
  have hZ : Nat.card (MulAction.orbit Z x) = 3 := eq_three_of_three_power
    Finite.one_lt_card (by omega) ((P.isPGroup'.to_subgroup Z).card_orbit x)
  have hsurj := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,hZ.trans hcard.symm⟩).2
  obtain ⟨z,hz⟩ := hsurj ⟨y,hy⟩
  obtain ⟨v,hv⟩ := MulAction.mem_orbit_iff.mp z.property
  obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr v.property)
  refine ⟨n,?_⟩
  rw [hn]
  exact hv.trans (congrArg Subtype.val hz)

theorem exists_two_ternary_cycle_seeds_of_card_six
    (G I : Type*) [Group G] [Finite G] [Finite I] [MulAction G I]
    [MulAction.IsPretransitive G I] (hI : Nat.card I = 6) :
    ∃ g : G, ∃ seeds : Fin 2 → I, ∀ i, ∃ j : Fin 2, ∃ n : ℕ, g^n • seeds j = i := by
  classical
  let P : Sylow 3 G := Classical.choice inferInstance
  let O := MulAction.orbitRel.Quotient P I
  let e : O ≃ Fin 2 := Finite.equivFinOfCardEq (sylow_three_orbit_count_of_card_six P hI)
  let s (j : Fin 2) : I := (e.symm j).out
  have hcard := sylow_three_orbit_card_of_card_six P hI
  obtain ⟨a,h₀,h₁⟩ := exists_moving_both
    (exists_moving_point P (s 0) (hcard (s 0))) (exists_moving_point P (s 1) (hcard (s 1)))
  have hmove (j : Fin 2) : a • s j ≠ s j := by
    fin_cases j
    · exact h₀
    · exact h₁
  refine ⟨a.val,s,fun i => ?_⟩
  let j := e (Quotient.mk'' i)
  have hi : i ∈ MulAction.orbit P (s j) := by
    change i ∈ MulAction.orbit P (e.symm j).out
    rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq']
    exact MulAction.orbitRel.Quotient.mem_orbit.mpr (e.symm_apply_apply _).symm
  obtain ⟨n,hn⟩ := exists_power_smul_eq P a (s j) (hcard _) (hmove j) hi
  exact ⟨j,n,hn⟩

end Erdos1162
end M925

section M931
open Equiv

namespace Erdos1162

theorem normal_prime_cycle_quotient_units_embedding {p : ℕ} (hp : p.Prime)
    (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = p) :
    ∃ j : (U ⧸ P) →* (ZMod p)ˣ, Function.Injective j := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  let N := Subgroup.normalizer (P : Set U)
  have hN : N = ⊤ := Subgroup.normalizer_eq_top_iff.mpr inferInstance
  let i : U →* N := {
    toFun := fun u => ⟨u,hN.symm ▸ Subgroup.mem_top u⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let ρ := P.normalizerMonoidHom.comp i
  have hker : ρ.ker = P := by
    change (P.normalizerMonoidHom.comp i).ker = P
    rw [← MonoidHom.comap_ker,Subgroup.normalizerMonoidHom_ker,centralizer_eq_self_of_card_eq_prime hp P hP]
    rfl
  let equiv : MulAut P ≃* (ZMod p)ˣ :=
    (IsCyclic.mulAutMulEquiv P).trans (Units.mapEquiv (ZMod.ringEquivCongr hP).toMulEquiv)
  let f := QuotientGroup.lift P ρ hker.ge
  have hf := (QuotientGroup.injective_lift_iff P ρ hker.ge).mpr hker.symm
  exact ⟨equiv.toMonoidHom.comp f,equiv.injective.comp hf⟩

local instance fiveCyclePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_units_card : Nat.card (ZMod 5)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

theorem five_cycle_normal_quotient_cyclic_and_card (U : Subgroup (Perm (Fin 5)))
    (P : Subgroup U) [P.Normal] (hP : Nat.card P = 5) :
    IsCyclic (U ⧸ P) ∧ (Nat.card (U ⧸ P) = 1 ∨ Nat.card (U ⧸ P) = 2 ∨ Nat.card (U ⧸ P) = 4) := by
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding (by decide : Nat.Prime 5) U P hP
  let : IsCyclic (ZMod 5)ˣ := ZMod.isCyclic_units_prime (by decide)
  have hd := Subgroup.card_dvd_of_injective j hj
  rw [five_units_card] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hpos : 0 < Nat.card (U ⧸ P) := Nat.card_pos
  have hne : Nat.card (U ⧸ P) ≠ 3 := by
    intro h
    rw [h] at hd
    exact (by decide : ¬ 3 ∣ 4) hd
  exact ⟨isCyclic_of_injective j hj,by omega⟩

end Erdos1162
end M931

section M936
open MulAction

namespace Erdos1162

private theorem prime_degree_normalizer_product_le {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (E : Subgroup G) [E.Normal] [IsPretransitive E (Fin p)] :
    ∃ P : Sylow p E, Nat.card P = p ∧
      Nat.card (Subgroup.normalizer (P : Set E))*Nat.card (G ⧸ E) ≤ p*(p-1) := by
  let P : Sylow p E := Classical.choice inferInstance
  have hP := prime_degree_sylow_card P
  let H := (P : Subgroup E).map E.subtype
  have hH : Nat.card H = p := by
    dsimp only [H]
    rw [Subgroup.card_map_of_injective E.subtype_injective]
    exact hP
  let N := Subgroup.normalizer (H : Set G)
  let A := Subgroup.normalizer (P : Set E)
  have hAN : A.map E.subtype ≤ N := Subgroup.le_normalizer_map E.subtype
  let π := QuotientGroup.mk' E
  let β := π.comp N.subtype
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective E
  have hE : E.map π = ⊥ := (Subgroup.map_eq_bot_iff E).mpr (QuotientGroup.ker_mk' E).ge
  have hmap : N.map π = ⊤ := by
    have hs := congrArg (fun M : Subgroup G => M.map π) (Sylow.normalizer_sup_eq_top P)
    change (N ⊔ E).map π = (⊤ : Subgroup G).map π at hs
    rwa [Subgroup.map_sup,hE,sup_bot_eq,Subgroup.map_top_of_surjective π hπ] at hs
  have hβ : Function.Surjective β := by
    intro q
    obtain ⟨g,hg,he⟩ := (show q ∈ N.map π from hmap.symm ▸ Subgroup.mem_top q)
    exact ⟨⟨g,hg⟩,he⟩
  let f (a : A) : β.ker :=
    ⟨⟨a.val.val,hAN ⟨a.val,a.property,rfl⟩⟩,(QuotientGroup.eq_one_iff a.val.val).mpr a.val.property⟩
  have hf : Function.Injective f := fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : β.ker => z.val.val) he))
  have hker := Nat.card_le_card_of_injective f hf
  have htotal := β.ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hβ,Subgroup.card_top] at htotal
  exact ⟨P,hP,(Nat.mul_le_mul_right _ hker).trans
    (htotal.le.trans (card_normalizer_le_of_card_eq_prime Fact.out H hH))⟩

theorem prime_degree_normal_transitive_quotient_card_le {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (E : Subgroup G) [E.Normal] [IsPretransitive E (Fin p)] : Nat.card (G ⧸ E) ≤ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,h⟩ := prime_degree_normalizer_product_le (p := p) E
  have hle : p ≤ Nat.card (Subgroup.normalizer (P : Set E)) := hP.symm.le.trans
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le Subgroup.le_normalizer))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hle).trans h) hp.pos

theorem prime_degree_perfect_normal_transitive_quotient_card_le {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (E : Subgroup G) [E.Normal] [IsPretransitive E (Fin p)] [Group.IsPerfect E] :
    2*Nat.card (G ⧸ E) ≤ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,h⟩ := prime_degree_normalizer_product_le (p := p) E
  have hle := Nat.mul_le_mul_right (Nat.card (G ⧸ E)) (prime_sylow_two_mul_le_normalizer P hP)
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [← mul_assoc,mul_comm p 2]
  exact hle.trans h

end Erdos1162
end M936

section M1033
open Equiv

namespace Erdos1162

set_option maxRecDepth 2048 in
private theorem support_four_involution_even {X : Type*} [Fintype X] [DecidableEq X]
    (g : Perm X) (hg : g ^ 2 = 1) (hs : g.support.card = 4) : Perm.sign g = 1 := by
  rw [Perm.sign_of_pow_two_eq_one hg, g.card_fixedPoints,
    Nat.sub_sub_self g.sum_cycleType_le, g.sum_cycleType, hs]
  decide

set_option maxRecDepth 2048 in
private theorem fin_five_even_of_square_ne_one :
    ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 2 ≠ 1 →
      g.support.card = 3 ∨ g ^ 5 = 1 := by
  decide +kernel

set_option maxRecDepth 2048 in
private theorem inverse_eq_self_of_square_eq_one {G : Type*} [Group G] {g : G}
    (h : g ^ 2 = 1) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)

set_option maxRecDepth 2048 in
private theorem exists_extend_domain_eq_of_support_subset {X : Type*} [Fintype X]
    [DecidableEq X] {s : Finset X} {k : ℕ} (e : Fin k ≃ ↥s) {g : Perm X}
    (hg : g.support ⊆ s) : ∃ g₀ : Perm (Fin k), Perm.extendDomainHom e g₀ = g := by
  let ι₀ : Perm ↥s →* Perm X := Perm.ofSubtype
  have h : g ∈ ι₀.range := Perm.mem_range_ofSubtype_iff.mpr (fun _ hx => hg hx)
  obtain ⟨g₁, hg₁⟩ := h
  refine ⟨e.permCongr.symm g₁, (show _ = ι₀ g₁ from ?_).trans hg₁⟩
  change (e.permCongr.symm g₁).extendDomain e = Perm.ofSubtype g₁
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ s
  · rw [Perm.extendDomain_apply_subtype _ _ hx, Perm.ofSubtype_apply_of_mem _ hx]
    exact congrArg (fun f : Perm ↥s => (f ⟨x, hx⟩ : X)) (e.permCongr.apply_symm_apply g₁)
  · rw [Perm.extendDomain_apply_not_subtype _ _ hx, Perm.ofSubtype_apply_of_not_mem _ hx]

set_option maxRecDepth 2048 in
theorem no_support_four_involution_pair_odd_intersection (M : Subgroup (Perm (Fin 9)))
    (hthree : ∀ g ∈ M, ¬ g.IsThreeCycle) (hfive : ∀ g ∈ M, orderOf g ≠ 5)
    (p q : Perm (Fin 9)) (hp : p ∈ M) (hq : q ∈ M) (hp₂ : p ^ 2 = 1) (hq₂ : q ^ 2 = 1)
    (hp4 : p.support.card = 4) (hq4 : q.support.card = 4) :
    (p.support ∩ q.support).card ≠ 1 ∧ (p.support ∩ q.support).card ≠ 3 := by
  constructor
  · intro hcard
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx' : x ∈ p.support ∩ q.support := by
      rw [hx]
      exact Finset.mem_singleton_self _
    obtain ⟨hxp, hxq⟩ := Finset.mem_inter.mp hx'
    have hqx : q x ∉ p.support := by
      intro hm
      have ht : q x ∈ p.support ∩ q.support :=
        Finset.mem_inter.mpr ⟨hm, Perm.apply_mem_support.mpr hxq⟩
      rw [hx, Finset.mem_singleton] at ht
      exact (Perm.mem_support.mp hxq) ht
    let c := (p * q) * (q * p)⁻¹
    have hcM : c ∈ M := M.mul_mem (M.mul_mem hp hq) (M.inv_mem (M.mul_mem hq hp))
    have hcne : c ≠ 1 := perm_commutator_ne_one_of_maps_support_outside p q hxp hqx
    have hcLe : c.support.card ≤ 3 := by
      simpa only [c, hcard, mul_one] using perm_commutator_support_card_le_three_inter p q
    have hcSign : Perm.sign c = 1 := by
      simp only [c, map_mul, map_inv]
      rw [mul_comm (Perm.sign q) (Perm.sign p), mul_inv_cancel]
    have hc₂ : c.support.card ≠ 2 := by
      intro ht
      have hs := (Perm.card_support_eq_two.mp ht).sign_eq
      rw [hcSign] at hs
      exact (by decide : (1 : ℤˣ) ≠ -1) hs
    have hc₃ : c.support.card = 3 := by
      have := Perm.two_le_card_support_of_ne_one hcne
      omega
    exact hthree c hcM (card_support_eq_three_iff.mp hc₃)
  · intro hcard
    have hd := Finset.card_sdiff_add_card_inter q.support p.support
    rw [Finset.inter_comm q.support p.support, hcard, hq4] at hd
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (show (q.support \ p.support).card = 1 by omega)
    have hx' : x ∈ q.support \ p.support := by
      rw [hx]
      exact Finset.mem_singleton_self _
    obtain ⟨hxq, hxp⟩ := Finset.mem_sdiff.mp hx'
    have hqxp : q x ∈ p.support := by
      by_contra h
      have ht : q x ∈ q.support \ p.support :=
        Finset.mem_sdiff.mpr ⟨Perm.apply_mem_support.mpr hxq, h⟩
      rw [hx, Finset.mem_singleton] at ht
      exact (Perm.mem_support.mp hxq) ht
    have hqxx : q (q x) = x := by
      simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
        congrArg (fun g : Perm (Fin 9) => g x) hq₂
    have hnonComm : p * q ≠ q * p :=
      perm_mul_ne_mul_of_maps_support_outside p q hqxp (by rwa [hqxx])
    have hsquare : (p * q) ^ 2 ≠ 1 := by
      intro hs
      apply hnonComm
      calc
        p * q = (p * q)⁻¹ := (inverse_eq_self_of_square_eq_one hs).symm
        _ = q * p := by
          rw [mul_inv_rev, inverse_eq_self_of_square_eq_one hp₂,
            inverse_eq_self_of_square_eq_one hq₂]
    let U := p.support ∪ q.support
    have hU : U.card = 5 := by
      have h := Finset.card_union_add_card_inter p.support q.support
      rw [hp4, hq4, hcard] at h
      change (p.support ∪ q.support).card = 5
      omega
    let e : Fin 5 ≃ ↥U := (Finset.equivFinOfCardEq hU).symm
    let ι : Perm (Fin 5) →* Perm (Fin 9) := Perm.extendDomainHom e
    obtain ⟨P, hP⟩ := exists_extend_domain_eq_of_support_subset e
      (g := p) (fun _ hx => Finset.mem_union_left _ hx)
    obtain ⟨Q, hQ⟩ := exists_extend_domain_eq_of_support_subset e
      (g := q) (fun _ hx => Finset.mem_union_right _ hx)
    change ι P = p at hP
    change ι Q = q at hQ
    have hι : Function.Injective ι := Perm.extendDomainHom_injective e
    have hP₂ : P ^ 2 = 1 := hι (by rw [map_pow, map_one, hP, hp₂])
    have hQ₂ : Q ^ 2 = 1 := hι (by rw [map_pow, map_one, hQ, hq₂])
    have hcardι (g : Perm (Fin 5)) : (ι g).support.card = g.support.card :=
      Perm.card_support_extend_domain e
    have hP4 : P.support.card = 4 := by rw [← hcardι, hP, hp4]
    have hQ4 : Q.support.card = 4 := by rw [← hcardι, hQ, hq4]
    have hPQ : ι (P * Q) = p * q := by rw [map_mul, hP, hQ]
    have hsq : (P * Q) ^ 2 ≠ 1 := by
      intro he
      apply hsquare
      have hh := congrArg (fun g => ι g) he
      rwa [map_pow, map_one, hPQ] at hh
    have hsign : Perm.sign (P * Q) = 1 := by
      rw [map_mul, support_four_involution_even P hP₂ hP4,
        support_four_involution_even Q hQ₂ hQ4, mul_one]
    rcases fin_five_even_of_square_ne_one (P * Q) hsign hsq with h₃ | h₅
    · apply hthree (p * q) (M.mul_mem hp hq)
      exact card_support_eq_three_iff.mp (by rw [← hPQ, hcardι, h₃])
    · have hpow : (p * q) ^ 5 = 1 := by
        have hh := congrArg (fun g => ι g) h₅
        rwa [map_pow, map_one, hPQ] at hh
      have hne : p * q ≠ 1 := fun h => hsquare (by simp [h])
      let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact hfive (p * q) (M.mul_mem hp hq) (orderOf_eq_prime hpow hne)

end Erdos1162
end M1033
