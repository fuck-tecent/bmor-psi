import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Group.Translate
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Support
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T28

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.Galois.FixedField
section
section
open IntermediateField
namespace IntermediateField
variable {K M : Type*} [Field K] [Field M] [Algebra K M]
theorem mem_fixedField_zpowers_iff' (σ : M ≃ₐ[K] M) (x : M) :
    x ∈ fixedField (Subgroup.zpowers σ) ↔ σ x = x := by
  rw [mem_fixedField_iff, Subgroup.forall_mem_zpowers]
  exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := σ) (a := x))
theorem finrank_fixedField_zpowers_mul_orderOf [FiniteDimensional K M]
    (σ : M ≃ₐ[K] M) :
    Module.finrank K (fixedField (Subgroup.zpowers σ)) * orderOf σ = Module.finrank K M := by
  rw [← Nat.card_zpowers, ← finrank_fixedField_eq_card, Module.finrank_mul_finrank]
theorem le_fixedField_iff_le_fixingSubgroup' (H : Subgroup (M ≃ₐ[K] M))
    (E : IntermediateField K M) : E ≤ fixedField H ↔ H ≤ E.fixingSubgroup := by
  constructor
  · intro h σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (mem_fixedField_iff _ _).1 (h hx) σ hσ
  · intro h x hx
    rw [mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (h hσ) x hx
theorem fixingSubgroup_fixedField_gc :
    GaloisConnection
      (OrderDual.toDual ∘
        (IntermediateField.fixingSubgroup : IntermediateField K M → Subgroup (M ≃ₐ[K] M)))
      ((IntermediateField.fixedField : Subgroup (M ≃ₐ[K] M) → IntermediateField K M) ∘
        OrderDual.ofDual) :=
  fun E H ↦ (le_fixedField_iff_le_fixingSubgroup' H.ofDual E).symm
theorem fixedField_fixingSubgroup (E : IntermediateField K M) [IsGalois E M] :
    fixedField E.fixingSubgroup = E := by
  apply le_antisymm
  · intro x hx
    rw [mem_fixedField_iff] at hx
    have hfixed (σ : M ≃ₐ[E] M) : σ x = x := by
      exact
        hx _ (E.fixingSubgroupEquiv.symm σ).2
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) x).mpr hfixed
    exact y.2
  · exact (le_fixedField_iff_le_fixingSubgroup' _ _).mpr le_rfl
theorem fixingSubgroup_fixedField_of_finite (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    fixingSubgroup (fixedField H) = H := by
  refine le_antisymm (fun σ hσ ↦ ?_) ((le_fixedField_iff_le_fixingSubgroup' _ _).mp le_rfl)
  rw [mem_fixingSubgroup_iff] at hσ
  obtain ⟨g, hg⟩ := FixedPoints.toAlgAut_surjective H M
    (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x ↦ hσ x x.2)
  have hgσ : (g : M ≃ₐ[K] M) = σ := AlgEquiv.ext fun z ↦ congrArg (fun τ ↦ τ z) hg
  exact hgσ ▸ g.2
instance finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    FiniteDimensional (fixedField H) M :=
  have := Fintype.ofFinite H
  inferInstanceAs (FiniteDimensional (FixedPoints.subfield H M) M)
instance isGalois_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    IsGalois (fixedField H) M :=
  IsGalois.of_fixed_field M H
end IntermediateField
namespace Subgroup
variable {K M : Type*} [Field K] [Field M] [Algebra K M]
@[simp]
theorem fixedField_iInf [FiniteDimensional K M] [IsGalois K M]
    {I : Sort*} (H : I → Subgroup (M ≃ₐ[K] M)) :
    fixedField (⨅ i, H i) = ⨆ i, fixedField (H i) := by
  have h := (IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)).symm.map_iSup
    (fun i ↦ OrderDual.toDual (H i))
  simpa only [IsGalois.intermediateFieldEquivSubgroup_symm_apply,
    ofDual_iSup, OrderDual.ofDual_toDual] using h
@[simp]
theorem fixedField_iSup {I : Sort*} (H : I → Subgroup (M ≃ₐ[K] M)) :
    fixedField (⨆ i, H i) = ⨅ i, fixedField (H i) :=
  (IntermediateField.fixingSubgroup_fixedField_gc (K := K) (M := M)).u_iInf
@[simp]
theorem fixedField_inf (H H' : Subgroup (M ≃ₐ[K] M)) [Finite H] [Finite H'] :
    fixedField (H ⊓ H') = fixedField H ⊔ fixedField H' := by
  let F := fixedField H ⊔ fixedField H'
  let := (IntermediateField.inclusion (le_sup_left : fixedField H ≤ F)).toAlgebra
  have : IsScalarTower (fixedField H) F M := .of_algebraMap_eq' rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois (fixedField H) F M
  have hfix : F.fixingSubgroup = H ⊓ H' := by
    rw [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite,
      fixingSubgroup_fixedField_of_finite]
  rw [← hfix, fixedField_fixingSubgroup]
@[simp]
theorem fixedField_sup (H H' : Subgroup (M ≃ₐ[K] M)) :
    fixedField (H ⊔ H') = fixedField H ⊓ fixedField H' := by
  simpa only [iSup_bool_eq, iInf_bool_eq, Bool.cond_true, Bool.cond_false] using
    fixedField_iSup (fun b : Bool => cond b H H')
theorem fixedField_sup_eq_top_iff (H : Subgroup (M ≃ₐ[K] M)) [Finite H]
    (E : IntermediateField K M) :
    fixedField H ⊔ E = ⊤ ↔ H ⊓ E.fixingSubgroup = ⊥ := by
  let F := fixedField H ⊔ E
  let := (IntermediateField.inclusion (le_sup_left : fixedField H ≤ F)).toAlgebra
  have : IsScalarTower (fixedField H) F M := .of_algebraMap_eq' rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois (fixedField H) F M
  constructor
  · intro h
    have := congrArg IntermediateField.fixingSubgroup h
    rwa [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite, fixingSubgroup_top] at this
  · intro h
    have hbot : F.fixingSubgroup = ⊥ := by
      rw [fixingSubgroup_sup, fixingSubgroup_fixedField_of_finite, h]
    have := congrArg fixedField hbot
    rwa [fixedField_fixingSubgroup, fixedField_bot] at this
end Subgroup
section
namespace IntermediateField
end IntermediateField
open IntermediateField
variable {K M : Type*} [Field K] [Field M] [Algebra K M]
theorem IntermediateField.fixingSubgroup_inf [FiniteDimensional K M] [IsGalois K M] (E E' : IntermediateField K M) :
    (E ⊓ E').fixingSubgroup = E.fixingSubgroup ⊔ E'.fixingSubgroup :=
  congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)).map_inf E E')
theorem IntermediateField.fixingSubgroup_iSup {ι : Sort*} (E : ι → IntermediateField K M) :
    (⨆ i, E i).fixingSubgroup = ⨅ i, (E i).fixingSubgroup := by
  ext σ
  rw [Subgroup.mem_iInf]
  exact ⟨fun h i ↦ fixingSubgroup_antitone (le_iSup E i) h,
    by simp [← Subgroup.zpowers_le, ← le_fixedField_iff_le_fixingSubgroup']⟩
theorem IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic (E : IntermediateField K M)
    [Algebra.IsAlgebraic K E] : IsClosed (E.fixingSubgroup : Set (M ≃ₐ[K] M)) := by
  have hE : E = ⨆ x : E, K⟮(x : M)⟯ := by
    refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun x ↦ adjoin_simple_le_iff.mpr x.2)
    exact le_iSup (fun y : E ↦ K⟮(y : M)⟯) ⟨x, hx⟩ (mem_adjoin_simple_self K x)
  rw [hE, fixingSubgroup_iSup, Subgroup.coe_iInf]
  refine isClosed_iInter fun x ↦ ?_
  have : FiniteDimensional K K⟮(x : M)⟯ :=
    adjoin.finiteDimensional
      (isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (R := K) x)).isIntegral
  exact fixingSubgroup_isClosed _
theorem IntermediateField.fixingSubgroup_inf_separableClosure (E : IntermediateField K M)
    [Algebra.IsAlgebraic K E] :
    (E ⊓ separableClosure K M).fixingSubgroup = E.fixingSubgroup := by
  have hM : ExpChar M (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K M).injective _
  have hS : ExpChar (separableClosure K E) (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K E)).injective _
  refine le_antisymm (fun σ hσ ↦ ?_) (fixingSubgroup_antitone inf_le_left)
  rw [mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  obtain ⟨n, y, hy⟩ :=
    IsPurelyInseparable.pow_mem (separableClosure K E) (ringExpChar K) (⟨x, hx⟩ : E)
  have hyM : ((y : E) : M) = x ^ ringExpChar K ^ n := by
    simpa using congrArg (algebraMap E M) hy
  have hyS : x ^ ringExpChar K ^ n ∈ separableClosure K M := by
    rw [← hyM]
    exact (map_mem_separableClosure_iff (IsScalarTower.toAlgHom K E M)).mpr y.2
  have hpow : σ x ^ ringExpChar K ^ n = x ^ ringExpChar K ^ n := by
    rw [← map_pow]
    exact hσ _ (mem_inf.mpr ⟨pow_mem hx _, hyS⟩)
  exact iterateFrobenius_inj M (ringExpChar K) n hpow
theorem IntermediateField.finrank_fixedField_eq_natCard (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    Module.finrank (fixedField H) M = Nat.card H := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H M
instance IntermediateField.finite_fixingSubgroup (E : IntermediateField K M) [FiniteDimensional E M] :
    Finite (fixingSubgroup E) :=
  .of_equiv _ (fixingSubgroupEquiv E).symm.toEquiv
theorem IntermediateField.finite_of_finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M))
    [FiniteDimensional (fixedField H) M] : Finite H :=
  letI := finite_fixingSubgroup (fixedField H)
  have hH : H ≤ fixingSubgroup (fixedField H) := (le_fixedField_iff_le_fixingSubgroup' _ _).mp le_rfl
  .of_injective (Set.inclusion hH) (Set.inclusion_injective hH)
theorem IntermediateField.card_fixingSubgroup_le (E : IntermediateField K M) [FiniteDimensional E M] :
    Nat.card (fixingSubgroup E) ≤ Module.finrank E M := by
  rw [Nat.card_congr (fixingSubgroupEquiv E).toEquiv, Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le
@[simp]
theorem TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple
    {G : Type*} [Group G]
    [MulSemiringAction G M] [SMulCommClass G K M] (x : M) :
    fixingSubgroup G (K⟮x⟯ : Set M) = MulAction.stabilizer G x := by
  ext σ
  rw [mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  simpa using forall_mem_adjoin_smul_eq_self_iff K (S := {x}) σ
@[simp]
theorem IntermediateField.fixingSubgroup_adjoin_simple (x : M) :
    K⟮x⟯.fixingSubgroup = MulAction.stabilizer (M ≃ₐ[K] M) x :=
  TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple x
theorem IntermediateField.mem_fixedField_stabilizer (x : M) :
    x ∈ fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x) :=
  (mem_fixedField_iff _ x).mpr fun _ hσ => hσ
theorem IntermediateField.apply_eq_apply_of_smul_eq_smul {X : Type*} [MulAction (M ≃ₐ[K] M) X] {x : X}
    {σ τ : M ≃ₐ[K] M} (h : σ • x = τ • x)
    (l : fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)) : σ l = τ l := by
  have hl : (τ⁻¹ * σ) (l : M) = l :=
    l.2 ⟨_, by rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]⟩
  conv_rhs => rw [← hl]
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
@[simp]
theorem IntermediateField.fixedField_stabilizer_eq_adjoin_simple [IsGalois K M] (x : M) :
    fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x) = K⟮x⟯ := by
  rw [← fixingSubgroup_adjoin_simple (K := K)]
  exact InfiniteGalois.fixedField_fixingSubgroup _
@[simp]
theorem IntermediateField.fixedField_iInf_stabilizer_eq_adjoin_range [IsGalois K M]
    {I : Sort*} (x : I → M) :
    fixedField (⨅ i, MulAction.stabilizer (M ≃ₐ[K] M) (x i)) =
      adjoin K (Set.range x) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin K (Set.range x)),
    Set.range_eq_iUnion, adjoin_iUnion, fixingSubgroup_iSup]
  simp_rw [fixingSubgroup_adjoin_simple]
@[simp]
theorem IntermediateField.adjoin_eq_top_of_fixedField_stabilizer [IsGalois K M] (x : M) :
    Algebra.adjoin K {(⟨x, mem_fixedField_stabilizer x⟩ :
      fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x))} = ⊤ := by
  set E := fixedField (MulAction.stabilizer (M ≃ₐ[K] M) x)
  set x' : E := ⟨x, mem_fixedField_stabilizer x⟩
  have hx' : IsAlgebraic K x' :=
    (isAlgebraic_algebraMap_iff (algebraMap E M).injective).mp (Algebra.IsAlgebraic.isAlgebraic x)
  have htop : K⟮x'⟯ = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact (fixedField_stabilizer_eq_adjoin_simple x).symm
  have h := adjoin_simple_toSubalgebra_of_isAlgebraic hx'
  rw [htop, IntermediateField.top_toSubalgebra] at h
  exact h.symm
section Restriction
variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]
theorem IntermediateField.apply_eq_self_of_forall_mem_inf (E : IntermediateField k Ω) [FiniteDimensional k E]
    [Normal k E] [IsGalois L Ω] {F : IntermediateField L Ω} (hF : F ≤ adjoin L (E : Set Ω))
    (σ : Ω ≃ₐ[L] Ω) (hσ : ∀ x ∈ E, x ∈ F → σ x = x) {x : Ω} (hx : x ∈ F) : σ x = x := by
  let r : (Ω ≃ₐ[L] Ω) →* (E ≃ₐ[k] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom k)
  have hr (τ : Ω ≃ₐ[L] Ω) (e : E) : ((r τ e : E) : Ω) = τ e :=
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars k) E e
  have hmem : r σ ∈ F.fixingSubgroup.map r := by
    rw [← fixingSubgroup_fixedField (F.fixingSubgroup.map r)]
    rintro ⟨e, he⟩
    apply Subtype.ext
    rw [AlgEquiv.smul_def, hr]
    refine hσ e e.2 ?_
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    rintro ⟨τ, hτ⟩
    simpa [hr] using congrArg Subtype.val (he ⟨r τ, Subgroup.mem_map_of_mem r hτ⟩)
  obtain ⟨τ, hτ, hστ⟩ := hmem
  have hagree : τ.toAlgHom.comp (adjoin L (E : Set Ω)).val =
      σ.toAlgHom.comp (adjoin L (E : Set Ω)).val := by
    apply adjoin_algHom_ext L
    intro z hz
    simpa [hr] using congrArg Subtype.val (DFunLike.congr_fun hστ ⟨z, hz⟩)
  have hxστ : τ x = σ x := DFunLike.congr_fun hagree ⟨x, hF hx⟩
  rw [← hxστ]
  exact hτ ⟨x, hx⟩
end Restriction
end
namespace Subgroup
variable {K M : Type*} [Field K] [Field M] [Algebra K M]
@[simp]
theorem fixedField_map_conj (H : Subgroup (M ≃ₐ[K] M)) (σ : M ≃ₐ[K] M) :
    fixedField (H.map (MulAut.conj σ)) = (fixedField H).map σ.toAlgHom := by
  ext x
  simp only [mem_fixedField_iff, IntermediateField.mem_map]
  constructor
  · intro h
    refine ⟨σ.symm x, fun g hg ↦ ?_, by simp⟩
    have hx := h (MulAut.conj σ g) (Subgroup.mem_map_of_mem _ hg)
    simpa [MulAut.conj_apply] using congrArg σ.symm hx
  · rintro ⟨y, hy, rfl⟩ g ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply] using congrArg σ (hy h hh)
end Subgroup
namespace FixedPoints
theorem isCyclic_algEquiv (G F : Type*) [Group G] [Field F] [MulSemiringAction G F] [Finite G]
    [IsCyclic G] : IsCyclic (F ≃ₐ[FixedPoints.subfield G F] F) :=
  isCyclic_of_surjective _ (FixedPoints.toAlgAut_surjective G F)
end FixedPoints
namespace AlgEquiv
variable {K M : Type*} [Field K] [Field M] [Algebra K M]
def toFixedFieldAlgEquiv (σ : M ≃ₐ[K] M) :
    M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M :=
  MulSemiringAction.toAlgAut (Subgroup.zpowers σ)
    (FixedPoints.subfield (Subgroup.zpowers σ) M) M ⟨σ, Subgroup.mem_zpowers σ⟩
@[simp]
theorem toFixedFieldAlgEquiv_apply (σ : M ≃ₐ[K] M) (x : M) :
    toFixedFieldAlgEquiv σ x = σ x :=
  (rfl)
@[simp]
theorem restrictScalars_toFixedFieldAlgEquiv (σ : M ≃ₐ[K] M) :
    AlgEquiv.restrictScalars K σ.toFixedFieldAlgEquiv = σ :=
  AlgEquiv.ext fun x ↦ toFixedFieldAlgEquiv_apply σ x
@[simp]
theorem zpowers_toFixedFieldAlgEquiv_eq_top (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)] :
    Subgroup.zpowers (toFixedFieldAlgEquiv σ) = ⊤ := by
  have h : Subgroup.zpowers (FixedPoints.toAlgAutMulEquiv (Subgroup.zpowers σ) M
      ⟨σ, Subgroup.mem_zpowers σ⟩) = ⊤ := by
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers, Subgroup.zpowers_mk_self_eq_top]
    simp
  exact h
theorem card_algEquiv_fixedField_zpowers (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)] :
    Nat.card (M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M) = orderOf σ := by
  have horder : orderOf (toFixedFieldAlgEquiv σ) = orderOf σ := by
    rw [← orderOf_injective (AlgEquiv.restrictScalarsHom K)
      (AlgEquiv.restrictScalarsHom_injective K) (toFixedFieldAlgEquiv σ),
      AlgEquiv.restrictScalarsHom_apply, restrictScalars_toFixedFieldAlgEquiv]
  rw [← Subgroup.card_top (G := M ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] M),
    ← zpowers_toFixedFieldAlgEquiv_eq_top σ, Nat.card_zpowers, horder]
theorem fixedField_zpowers_mul_comm (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (a b : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) : a * b = b * a :=
  have : IsCyclic (M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, σ.zpowers_toFixedFieldAlgEquiv_eq_top⟩
  IsCyclic.commGroup.mul_comm a b
theorem restrictScalars_mem_zpowers (σ : M ≃ₐ[K] M) [Finite (Subgroup.zpowers σ)]
    (τ : M ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] M) :
    AlgEquiv.restrictScalars K τ ∈ Subgroup.zpowers σ := by
  refine (IntermediateField.fixingSubgroup_fixedField_of_finite (Subgroup.zpowers σ)).le ?_
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact τ.commutes ⟨x, hx⟩
end AlgEquiv
namespace TauCeti
theorem natCard_algEquiv_dvd_finrank (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : Nat.card (E ≃ₐ[F] E) ∣ Module.finrank F E := by
  rw [← Subgroup.card_top (G := E ≃ₐ[F] E),
    ← IntermediateField.finrank_fixedField_eq_card (H := (⊤ : Subgroup (E ≃ₐ[F] E)))]
  simpa only [IntermediateField.finrank_bot'] using
    (IntermediateField.finrank_dvd_of_le_left
      (bot_le : (⊥ : IntermediateField F E) ≤
        IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E))))
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.FixedField
section
section
open WeierstrassCurve WeierstrassCurve.Affine
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic] (Φ Ψ : AddSubgroup (W⁄F).toAffine.Point)
noncomputable def translationSubgroup : Subgroup (W.FunctionField ≃ₐ[F] W.FunctionField) :=
  Φ.toSubgroup.map (translationHom W)
@[simp]
theorem mem_translationSubgroup_iff {σ : W.FunctionField ≃ₐ[F] W.FunctionField} :
    σ ∈ translationSubgroup W Φ ↔ ∃ P ∈ Φ, translation W P = σ := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨Multiplicative.toAdd P, hP, (translationHom_apply W P).symm⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨Multiplicative.ofAdd P, hP, translationHom_apply W (Multiplicative.ofAdd P)⟩
theorem translation_mem_translationSubgroup {P : (W⁄F).toAffine.Point} (hP : P ∈ Φ) :
    translation W P ∈ translationSubgroup W Φ :=
  (mem_translationSubgroup_iff W Φ).mpr ⟨P, hP, rfl⟩
theorem translationSubgroup_mono : Monotone (translationSubgroup W) := fun _ _ h _ hσ ↦ by
  obtain ⟨P, hP, rfl⟩ := (mem_translationSubgroup_iff W _).mp hσ
  exact translation_mem_translationSubgroup W _ (h hP)
noncomputable def translationMulEquiv : Multiplicative Φ ≃* translationSubgroup W Φ :=
  Φ.toSubgroup.equivMapOfInjective (translationHom W) (translationHom_injective W)
@[simp]
theorem translationMulEquiv_apply (P : Multiplicative Φ) :
    (translationMulEquiv W Φ P : W.FunctionField ≃ₐ[F] W.FunctionField) =
      translation W ((Multiplicative.toAdd P : Φ) : (W⁄F).toAffine.Point) :=
  (Subgroup.coe_equivMapOfInjective_apply _ _ _ _).trans (translationHom_apply W _)
instance finite_translationSubgroup [Finite Φ] : Finite (translationSubgroup W Φ) :=
  .of_equiv _ (translationMulEquiv W Φ).toEquiv
theorem card_translationSubgroup : Nat.card (translationSubgroup W Φ) = Nat.card Φ :=
  (Nat.card_congr (translationMulEquiv W Φ).toEquiv).symm
noncomputable def translationFixedField : IntermediateField F W.FunctionField :=
  IntermediateField.fixedField (translationSubgroup W Φ)
@[simp]
theorem mem_translationFixedField_iff {z : W.FunctionField} :
    z ∈ translationFixedField W Φ ↔ ∀ P ∈ Φ, translation W P z = z := by
  rw [translationFixedField, IntermediateField.mem_fixedField_iff]
  exact ⟨fun h P hP ↦ h _ (translation_mem_translationSubgroup W Φ hP),
    fun h σ hσ ↦ by obtain ⟨P, hP, rfl⟩ := (mem_translationSubgroup_iff W Φ).mp hσ; exact h P hP⟩
theorem translationFixedField_antitone : Antitone (translationFixedField W) := fun _ _ h _ hz ↦
  (mem_translationFixedField_iff W _).mpr fun P hP ↦
    (mem_translationFixedField_iff W _).mp hz P (h hP)
instance finiteDimensional_translationFixedField [Finite Φ] :
    FiniteDimensional (translationFixedField W Φ) W.FunctionField :=
  inferInstanceAs (FiniteDimensional
    (FixedPoints.subfield (translationSubgroup W Φ) W.FunctionField) W.FunctionField)
instance isGalois_translationFixedField [Finite Φ] :
    IsGalois (translationFixedField W Φ) W.FunctionField :=
  IsGalois.of_fixed_field W.FunctionField (translationSubgroup W Φ)
theorem finrank_translationFixedField [Finite Φ] :
    Module.finrank (translationFixedField W Φ) W.FunctionField = Nat.card Φ := by
  have : Fintype (translationSubgroup W Φ) := Fintype.ofFinite _
  rw [← card_translationSubgroup W Φ, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card (translationSubgroup W Φ) W.FunctionField
theorem fixingSubgroup_translationFixedField [Finite Φ] :
    (translationFixedField W Φ).fixingSubgroup = translationSubgroup W Φ :=
  IntermediateField.fixingSubgroup_fixedField_of_finite (translationSubgroup W Φ)
noncomputable def translationFixingSubgroup (L : IntermediateField F W.FunctionField) :
    AddSubgroup (W⁄F).toAffine.Point :=
  Subgroup.toAddSubgroup' (L.fixingSubgroup.comap (translationHom W))
@[simp]
theorem mem_translationFixingSubgroup_iff {L : IntermediateField F W.FunctionField}
    {P : (W⁄F).toAffine.Point} :
    P ∈ translationFixingSubgroup W L ↔ ∀ z ∈ L, translation W P z = z := by
  rw [translationFixingSubgroup, Subgroup.mem_toAddSubgroup', Subgroup.mem_comap,
    translationHom_apply, IntermediateField.mem_fixingSubgroup_iff]
  rfl
theorem translationFixingSubgroup_antitone : Antitone (translationFixingSubgroup W) :=
  fun _ _ h _ hP ↦ (mem_translationFixingSubgroup_iff W).mpr fun z hz ↦
    (mem_translationFixingSubgroup_iff W).mp hP z (h hz)
theorem le_translationFixingSubgroup_iff_le_translationFixedField
    (L : IntermediateField F W.FunctionField) :
    Φ ≤ translationFixingSubgroup W L ↔ L ≤ translationFixedField W Φ :=
  ⟨fun h z hz ↦ (mem_translationFixedField_iff W Φ).mpr fun _P hP ↦
      (mem_translationFixingSubgroup_iff W).mp (h hP) z hz,
    fun h P hP ↦ (mem_translationFixingSubgroup_iff W).mpr fun _z hz ↦
      (mem_translationFixedField_iff W Φ).mp (h hz) P hP⟩
theorem le_translationFixedField_translationFixingSubgroup
    (L : IntermediateField F W.FunctionField) :
    L ≤ translationFixedField W (translationFixingSubgroup W L) :=
  (le_translationFixingSubgroup_iff_le_translationFixedField W _ L).mp le_rfl
theorem translationFixingSubgroup_translationFixedField [Finite Φ] :
    translationFixingSubgroup W (translationFixedField W Φ) = Φ := by
  ext P
  rw [mem_translationFixingSubgroup_iff,
    ← IntermediateField.mem_fixingSubgroup_iff (translationFixedField W Φ) (translation W P),
    fixingSubgroup_translationFixedField, mem_translationSubgroup_iff]
  exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ translation_injective W hQP ▸ hQ, fun hP ↦ ⟨P, hP, rfl⟩⟩
private noncomputable def toFixingSubgroup (L : IntermediateField F W.FunctionField)
    (P : translationFixingSubgroup W L) : L.fixingSubgroup :=
  ⟨translation W (P : (W⁄F).toAffine.Point), (IntermediateField.mem_fixingSubgroup_iff L _).mpr
    ((mem_translationFixingSubgroup_iff W).mp P.2)⟩
private theorem toFixingSubgroup_injective (L : IntermediateField F W.FunctionField) :
    Function.Injective (toFixingSubgroup W L) := fun _ _ h ↦
  Subtype.ext (translation_injective W (by simpa only [toFixingSubgroup, Subtype.mk.injEq] using h))
instance finite_translationFixingSubgroup (L : IntermediateField F W.FunctionField)
    [FiniteDimensional L W.FunctionField] : Finite (translationFixingSubgroup W L) :=
  .of_injective _ (toFixingSubgroup_injective W L)
theorem card_translationFixingSubgroup_le (L : IntermediateField F W.FunctionField)
    [FiniteDimensional L W.FunctionField] :
    Nat.card (translationFixingSubgroup W L) ≤ Module.finrank L W.FunctionField :=
  (Nat.card_le_card_of_injective _ (toFixingSubgroup_injective W L)).trans
    (IntermediateField.card_fixingSubgroup_le L)
theorem finite_of_finiteDimensional_translationFixedField
    [FiniteDimensional (translationFixedField W Φ) W.FunctionField] : Finite Φ :=
  letI : FiniteDimensional (IntermediateField.fixedField (translationSubgroup W Φ))
      W.FunctionField := by
    rw [← translationFixedField]
    infer_instance
  have : Finite (translationSubgroup W Φ) :=
    IntermediateField.finite_of_finiteDimensional_fixedField (translationSubgroup W Φ)
  .of_equiv _ (translationMulEquiv W Φ).symm.toEquiv
theorem eq_of_translationFixedField_eq [Finite Φ]
    (h : translationFixedField W Φ = translationFixedField W Ψ) : Φ = Ψ := by
  have : FiniteDimensional (translationFixedField W Ψ) W.FunctionField := by
    rw [← h]; infer_instance
  have : Finite Ψ := finite_of_finiteDimensional_translationFixedField W Ψ
  rw [← translationFixingSubgroup_translationFixedField W Φ, h,
    translationFixingSubgroup_translationFixedField W Ψ]
theorem card_translationFixingSubgroup_dvd_finSepDegree (L : IntermediateField F W.FunctionField)
    [FiniteDimensional L W.FunctionField] :
    Nat.card (translationFixingSubgroup W L) ∣ Field.finSepDegree L W.FunctionField := by
  have hle := le_translationFixedField_translationFixingSubgroup W L
  have hsep : Algebra.IsSeparable (IntermediateField.extendScalars hle) W.FunctionField := by
    change Algebra.IsSeparable (translationFixedField W (translationFixingSubgroup W L))
      W.FunctionField
    infer_instance
  have hrk : Module.finrank (IntermediateField.extendScalars hle) W.FunctionField =
      Nat.card (translationFixingSubgroup W L) := by
    change Module.finrank (translationFixedField W (translationFixingSubgroup W L))
      W.FunctionField = _
    exact finrank_translationFixedField W _
  have htop : Field.finSepDegree (IntermediateField.extendScalars hle) W.FunctionField =
      Nat.card (translationFixingSubgroup W L) := by
    rw [Field.finSepDegree_eq_finrank_of_isSeparable, hrk]
  rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic L
    (IntermediateField.extendScalars hle) W.FunctionField, htop]
  exact Dvd.intro_left _ rfl
theorem card_translationFixingSubgroup_eq_finrank_iff (L : IntermediateField F W.FunctionField)
    [FiniteDimensional L W.FunctionField] :
    Nat.card (translationFixingSubgroup W L) = Module.finrank L W.FunctionField ↔
      translationFixedField W (translationFixingSubgroup W L) ≤ L := by
  have hle := le_translationFixedField_translationFixingSubgroup W L
  rw [← finrank_translationFixedField W (translationFixingSubgroup W L), eq_comm,
    ← IntermediateField.eq_iff_finrank_eq_of_le' hle]
  exact ⟨fun h ↦ h.ge, le_antisymm hle⟩
theorem card_translationFixingSubgroup_eq_finrank_of_forall_exists_translation
    (L : IntermediateField F W.FunctionField) [FiniteDimensional L W.FunctionField]
    [IsGalois L W.FunctionField]
    (h : ∀ σ ∈ L.fixingSubgroup, ∃ P : (W⁄F).toAffine.Point, translation W P = σ) :
    Nat.card (translationFixingSubgroup W L) = Module.finrank L W.FunctionField := by
  have hsurj : Function.Surjective (toFixingSubgroup W L) := fun σ ↦ by
    obtain ⟨P, hP⟩ := h σ σ.2
    exact ⟨⟨P, (mem_translationFixingSubgroup_iff W).2 fun z hz ↦ by
      rw [hP]; exact (IntermediateField.mem_fixingSubgroup_iff L _).1 σ.2 z hz⟩,
      Subtype.ext hP⟩
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨toFixingSubgroup_injective W L, hsurj⟩),
    Nat.card_congr (IntermediateField.fixingSubgroupEquiv L).toEquiv,
    IsGalois.card_aut_eq_finrank]
theorem card_translationFixingSubgroup_eq_finrank_iff_isGalois_and_forall_exists_translation
    (L : IntermediateField F W.FunctionField) [FiniteDimensional L W.FunctionField] :
    Nat.card (translationFixingSubgroup W L) = Module.finrank L W.FunctionField ↔
      IsGalois L W.FunctionField ∧
        ∀ σ ∈ L.fixingSubgroup, ∃ P : (W⁄F).toAffine.Point, translation W P = σ := by
  refine ⟨fun h ↦ ?_, fun ⟨hgal, h⟩ ↦
    card_translationFixingSubgroup_eq_finrank_of_forall_exists_translation W L h⟩
  have hfix : translationFixedField W (translationFixingSubgroup W L) = L :=
    le_antisymm ((card_translationFixingSubgroup_eq_finrank_iff W L).1 h)
      (le_translationFixedField_translationFixingSubgroup W L)
  refine ⟨hfix ▸ isGalois_translationFixedField W (translationFixingSubgroup W L), fun σ hσ ↦ ?_⟩
  rw [← hfix, fixingSubgroup_translationFixedField W (translationFixingSubgroup W L),
    mem_translationSubgroup_iff] at hσ
  obtain ⟨P, _, hP⟩ := hσ
  exact ⟨P, hP⟩
end WeierstrassCurve.Affine
section
namespace TauCeti
end TauCeti
open TauCeti
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
noncomputable local instance TauCeti.instOffiniteAt776L180 (X0 : Type*) [Finite X0] : Fintype X0 := Fintype.ofFinite X0
@[simp]
theorem WeierstrassCurve.Affine.translation_sum (P : Φ) (f : W.FunctionField) :
    translation W P (∑ Q : Φ, translation W Q f) = ∑ Q : Φ, translation W Q f := by
  rw [map_sum]
  simpa only [translate_apply, sub_neg_eq_add, AddSubgroup.coe_add, translation_add,
    AlgEquiv.trans_apply] using sum_translate (-P) (fun Q : Φ ↦ translation W Q f)
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
noncomputable def ker (φ : Isogeny W₁ W₂) : AddSubgroup (W₁⁄F).toAffine.Point :=
  translationFixingSubgroup W₁ φ.fieldPullback.fieldRange
theorem ker_def (φ : Isogeny W₁ W₂) :
    φ.ker = translationFixingSubgroup W₁ φ.fieldPullback.fieldRange := (rfl)
@[simp]
theorem mem_ker_iff {φ : Isogeny W₁ W₂} {P : (W₁⁄F).toAffine.Point} :
    P ∈ φ.ker ↔ ∀ z ∈ φ.fieldPullback.fieldRange, translation W₁ P z = z := by
  rw [ker_def]; exact mem_translationFixingSubgroup_iff W₁
theorem mem_ker_iff_comp_pullback_eq {φ : Isogeny W₁ W₂} {P : (W₁⁄F).toAffine.Point} :
    P ∈ φ.ker ↔ (translation W₁ P).toAlgHom.comp φ.pullback = φ.pullback := by
  rw [mem_ker_iff]
  constructor
  · intro h
    refine CoordinateRing.algHom_ext ?_ ?_ <;>
      · rw [AlgHom.comp_apply]
        exact h _ ⟨_, fieldPullback_algebraMap _ _⟩
  · intro hcoord
    have hfield : (translation W₁ P).toAlgHom.comp φ.fieldPullback = φ.fieldPullback :=
      fieldPullback_unique _ _ fun x ↦ by
        rw [AlgHom.comp_apply, fieldPullback_algebraMap, ← AlgHom.comp_apply, hcoord]
    rintro _ ⟨z, rfl⟩
    simpa using DFunLike.congr_fun hfield z
theorem mem_ker_iff_map_tautologicalPoint_eq [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    {P : (W₁⁄F).toAffine.Point} :
    P ∈ φ.ker ↔
      Point.map (translation W₁ P).toAlgHom (CoordinatePullback.tautologicalPoint φ.pullback) =
        CoordinatePullback.tautologicalPoint φ.pullback := by
  rw [mem_ker_iff_comp_pullback_eq, ← CoordinatePullback.tautologicalPoint_comp,
    CoordinatePullback.tautologicalPoint_injective.eq_iff]
instance finite_ker (φ : Isogeny W₁ W₂) : Finite φ.ker :=
  φ.ker_def ▸ finite_translationFixingSubgroup W₁ φ.fieldPullback.fieldRange
theorem ker_le_ker_comp {W₃ : WeierstrassCurve.Affine F} (ψ : Isogeny W₂ W₃)
    (φ : Isogeny W₁ W₂) : φ.ker ≤ (ψ.comp φ).ker := by
  rw [ker_def, ker_def]
  refine translationFixingSubgroup_antitone W₁ ?_
  rintro _ ⟨z, rfl⟩
  exact AlgHom.mem_fieldRange.2 ⟨ψ.fieldPullback z, by rw [comp_fieldPullback]; rfl⟩
theorem card_ker_dvd_separableDegree (φ : Isogeny W₁ W₂) :
    Nat.card φ.ker ∣ φ.separableDegree := by
  have := φ.finiteDimensional
  rw [ker_def, separableDegree_def]
  exact card_translationFixingSubgroup_dvd_finSepDegree W₁ _
theorem card_ker_le_separableDegree (φ : Isogeny W₁ W₂) :
    Nat.card φ.ker ≤ φ.separableDegree :=
  Nat.le_of_dvd φ.separableDegree_pos φ.card_ker_dvd_separableDegree
theorem card_ker_le_degree (φ : Isogeny W₁ W₂) : Nat.card φ.ker ≤ φ.degree :=
  φ.card_ker_le_separableDegree.trans <| by
    rw [separableDegree_def, degree_def]; exact Field.finSepDegree_le_finrank _ _
theorem ker_eq_bot_of_separableDegree_eq_one {φ : Isogeny W₁ W₂} (h : φ.separableDegree = 1) :
    φ.ker = ⊥ :=
  φ.ker.eq_bot_of_card_le (h ▸ φ.card_ker_le_separableDegree)
theorem card_ker_eq_degree_iff (φ : Isogeny W₁ W₂) :
    Nat.card φ.ker = φ.degree ↔
      translationFixedField W₁ φ.ker ≤ φ.fieldPullback.fieldRange := by
  have := φ.finiteDimensional
  rw [ker_def, degree_def]
  exact card_translationFixingSubgroup_eq_finrank_iff W₁ _
theorem card_ker_eq_degree_of_forall_exists_translation (φ : Isogeny W₁ W₂)
    [IsGalois φ.fieldPullback.fieldRange W₁.FunctionField]
    (h : ∀ σ ∈ φ.fieldPullback.fieldRange.fixingSubgroup,
      ∃ P : (W₁⁄F).toAffine.Point, translation W₁ P = σ) :
    Nat.card φ.ker = φ.degree := by
  have := φ.finiteDimensional
  rw [ker_def, degree_def]
  exact card_translationFixingSubgroup_eq_finrank_of_forall_exists_translation W₁ _ h
theorem card_ker_eq_degree_iff_isGalois_and_forall_exists_translation (φ : Isogeny W₁ W₂) :
    Nat.card φ.ker = φ.degree ↔
      IsGalois φ.fieldPullback.fieldRange W₁.FunctionField ∧
        ∀ σ ∈ φ.fieldPullback.fieldRange.fixingSubgroup,
          ∃ P : (W₁⁄F).toAffine.Point, translation W₁ P = σ := by
  have := φ.finiteDimensional
  rw [ker_def, degree_def]
  exact card_translationFixingSubgroup_eq_finrank_iff_isGalois_and_forall_exists_translation W₁ _
@[simp]
theorem ker_id (W : WeierstrassCurve.Affine F) [W.IsElliptic] : (id W).ker = ⊥ :=
  ker_eq_bot_of_separableDegree_eq_one (separableDegree_id W)
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic
section
section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate
namespace TauCeti
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
namespace Isogeny
noncomputable def psiFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψ n))
noncomputable def omegaFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ω n))
noncomputable def phiFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.φ n))
noncomputable def psicFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψc n))
noncomputable def mulByIntX (n : ℤ) : W.FunctionField :=
  phiFunctionField W n / psiFunctionField W n ^ 2
noncomputable def mulByIntY (n : ℤ) : W.FunctionField :=
  omegaFunctionField W n / psiFunctionField W n ^ 3
theorem psiFunctionField_def (n : ℤ) : psiFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψ n)) := (rfl)
theorem omegaFunctionField_def (n : ℤ) : omegaFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ω n)) := (rfl)
theorem phiFunctionField_def (n : ℤ) : phiFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.φ n)) := (rfl)
theorem psicFunctionField_def (n : ℤ) : psicFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψc n)) := (rfl)
theorem phiFunctionField_eq_algebraMap (n : ℤ) :
    phiFunctionField W n = algebraMap F[X] W.FunctionField (W.Φ n) := by
  rw [phiFunctionField_def, Affine.CoordinateRing.mk_φ,
    WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply]
theorem mulByIntX_def (n : ℤ) :
    mulByIntX W n = phiFunctionField W n / psiFunctionField W n ^ 2 := (rfl)
theorem mulByIntY_def (n : ℤ) :
    mulByIntY W n = omegaFunctionField W n / psiFunctionField W n ^ 3 := (rfl)
private theorem smulEval_genericPoint_Z (n : ℤ) :
  smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 2 =
      psiFunctionField W n := by
  dsimp only [smulEval, Function.comp_def]
  change ((W.map (algebraMap F W.FunctionField)).ψ n).evalEval W.genericX W.genericY = _
  rw [map_ψ, psiFunctionField]
  exact Affine.evalEval_genericX_genericY W (W.ψ n)
private theorem smulEval_genericPoint_X (n : ℤ) :
    smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 0 =
      phiFunctionField W n := by
  dsimp only [smulEval, Function.comp_def]
  change ((W.map (algebraMap F W.FunctionField)).φ n).evalEval W.genericX W.genericY = _
  rw [map_φ, phiFunctionField]
  exact Affine.evalEval_genericX_genericY W (W.φ n)
private theorem smulEval_genericPoint_Y (n : ℤ) :
    smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 1 =
      omegaFunctionField W n := by
  dsimp only [smulEval, Function.comp_def]
  change ((W.map (algebraMap F W.FunctionField)).ω n).evalEval W.genericX W.genericY = _
  rw [map_ω, omegaFunctionField]
  exact Affine.evalEval_genericX_genericY W (W.ω n)
@[simp]
theorem psiFunctionField_sq (n : ℤ) : psiFunctionField W n ^ 2 =
      algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (C (W.ΨSq n))) := by
  rw [psiFunctionField, ← map_pow, Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]
theorem psiFunctionField_two_mul (n : ℤ) :
    psiFunctionField W (2 * n) =
      algebraMap F[X] W.FunctionField (W.preΨ (2 * n)) * psiFunctionField W 2 := by
  have h2 : psiFunctionField W 2 =
      algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W W.ψ₂) := by
    rw [psiFunctionField_def, WeierstrassCurve.ψ_two]
  rw [psiFunctionField_def, Affine.CoordinateRing.mk_ψ, WeierstrassCurve.Ψ, h2]
  simp only [even_two_mul, ite_true, map_mul, Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply]
@[simp]
theorem aeval_genericX_Φ (n : ℤ) : aeval W.genericX (W.Φ n) = phiFunctionField W n := by
  rw [phiFunctionField_eq_algebraMap, W.algebraMap_eq_aeval_genericX]
@[simp]
theorem aeval_genericX_ΨSq (n : ℤ) : aeval W.genericX (W.ΨSq n) = psiFunctionField W n ^ 2 := by
  rw [psiFunctionField_sq, WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    W.algebraMap_eq_aeval_genericX]
theorem mulByIntX_mul_aeval_ΨSq (n : ℤ) (hn : psiFunctionField W n ≠ 0) :
    mulByIntX W n * aeval W.genericX (W.ΨSq n) = aeval W.genericX (W.Φ n) := by
  rw [aeval_genericX_Φ, aeval_genericX_ΨSq, mulByIntX_def]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 hn)
theorem equation_mulByInt [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (W⁄W.FunctionField).toAffine.Equation (mulByIntX W n) (mulByIntY W n) := by
  have hns := W.nonsingular_genericX_genericY
  have hsmul : Jacobian.Nonsingular (W⁄W.FunctionField).toAffine.toJacobian
      (smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n) :=
    nonsingular_smulEval _ hns n
  have hZ : smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 2 ≠ 0 := by
    rw [smulEval_genericPoint_Z]; exact hn
  have hJ := (Jacobian.equation_of_Z_ne_zero hZ).mp hsmul.1
  rwa [smulEval_genericPoint_X, smulEval_genericPoint_Y, smulEval_genericPoint_Z,
    ← mulByIntX_def, ← mulByIntY_def] at hJ
private theorem ΨSq_eq_zero_of_psiFunctionField_eq_zero {n : ℤ}
    (h : psiFunctionField W n = 0) : W.ΨSq n = 0 := by
  have hzero : algebraMap W.CoordinateRing W.FunctionField
      (Affine.CoordinateRing.mk W (C (W.ΨSq n))) = 0 := by
    rw [← psiFunctionField_sq, h, zero_pow two_ne_zero]
  rw [AdjoinRoot.mk_C] at hzero
  exact FaithfulSMul.algebraMap_injective F[X] W.CoordinateRing
    ((FaithfulSMul.algebraMap_injective W.CoordinateRing W.FunctionField
      (hzero.trans (map_zero _).symm)).trans (map_zero _).symm)
theorem psiFunctionField_ne_zero {n : ℤ} (hn : (n : F) ≠ 0) : psiFunctionField W n ≠ 0 :=
  fun h ↦ WeierstrassCurve.ΨSq_ne_zero W hn (ΨSq_eq_zero_of_psiFunctionField_eq_zero W h)
theorem psiFunctionField_ne_zero_of_Δ_ne_zero (hΔ : W.Δ ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    psiFunctionField W n ≠ 0 :=
  fun h ↦ WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero W hΔ hn
    (ΨSq_eq_zero_of_psiFunctionField_eq_zero W h)
noncomputable def mulByIntPullback [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    CoordinatePullback W W :=
  Affine.CoordinateRing.evalAlgHom (equation_mulByInt W hn)
noncomputable abbrev mulByIntPullbackOfNeZero [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    CoordinatePullback W W :=
  mulByIntPullback W (psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn)
@[simp]
theorem mulByIntPullback_mk [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) (p : F[X][Y]) :
    mulByIntPullback W hn (Affine.CoordinateRing.mk W p) =
      (p.map (mapRingHom (algebraMap F W.FunctionField))).evalEval (mulByIntX W n)
        (mulByIntY W n) :=
  Affine.CoordinateRing.evalAlgHom_mk _ p
@[simp]
theorem mulByIntPullback_X [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    mulByIntPullback W hn (AdjoinRoot.of W.polynomial X) = mulByIntX W n := by
  simp [mulByIntPullback]
@[simp]
theorem mulByIntPullback_Y [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    mulByIntPullback W hn (AdjoinRoot.root W.polynomial) = mulByIntY W n := by
  simp [mulByIntPullback]
section TautologicalPoint
open WeierstrassCurve.Affine
@[simp]
theorem tautologicalPoint_mulByIntPullback [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (mulByIntPullback W hn).tautologicalPoint = n • W.genericPoint := by
  have hns' : (W⁄W.FunctionField).toAffine.Nonsingular (mulByIntX W n) (mulByIntY W n) :=
    equation_iff_nonsingular.mp (equation_mulByInt W hn)
  have hnsEval : Jacobian.Nonsingular (W⁄W.FunctionField).toAffine.toJacobian
      (smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n) :=
    nonsingular_smulEval _ W.nonsingular_genericX_genericY n
  have hpoint : n • Jacobian.Point.fromAffine
        (Affine.Point.some _ _ W.nonsingular_genericX_genericY) =
      (⟨(Jacobian.nonsingularLift_iff _).2 hnsEval⟩ :
        (W⁄W.FunctionField).toAffine.toJacobian.Point) := by
    rw [Jacobian.Point.ext_iff]
    exact zsmul_point_eq_smulEval _ W.nonsingular_genericX_genericY n
  have hZ : smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 2 ≠ 0 := by
    rw [smulEval_genericPoint_Z]
    exact hn
  have hsmul : n • W.genericPoint = Affine.Point.some _ _ hns' := by
    have h := congrArg (Jacobian.Point.toAffineAddEquiv (W⁄W.FunctionField)) hpoint
    simp only [map_zsmul, Jacobian.Point.toAffineAddEquiv_apply] at h
    rw [Jacobian.Point.fromAffine_some, Jacobian.Point.toAffineLift_some] at h
    rw [Jacobian.Point.toAffineLift_of_Z_ne_zero hZ] at h
    simpa only [genericPoint_eq_some, smulEval_genericPoint_X, smulEval_genericPoint_Y,
      smulEval_genericPoint_Z, mulByIntX_def, mulByIntY_def] using h
  rw [hsmul]
  refine Point.eq_of_coords (CoordinatePullback.tautologicalPoint_ne_zero _)
    (Point.some_ne_zero _) ?_ ?_
  · rw [CoordinatePullback.xCoord_tautologicalPoint, Point.xCoord_some, mulByIntPullback_X]
  · rw [CoordinatePullback.yCoord_tautologicalPoint, Point.yCoord_some, mulByIntPullback_Y]
end TautologicalPoint
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
section
section
open Polynomial
namespace WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem monic_Φ_sub_C_mul_ΨSq (n : ℤ) (c : R) : (W.Φ n - C c * W.ΨSq n).Monic := by
  nontriviality R
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Φ_zero]
  refine Monic.sub_of_left (W.leadingCoeff_Φ n) (degree_lt_degree ?_)
  rw [natDegree_Φ]
  exact (natDegree_C_mul_le _ _).trans_lt <|
    (W.natDegree_ΨSq_le n).trans_lt <| Nat.sub_one_lt <| by simpa using hn
section Root
variable {A : Type*} [CommRing A] [Algebra R A]
theorem aeval_Φ_sub_C_mul_ΨSq_eq_zero_iff {n : ℤ} {x : A} {c : R} :
    aeval x (W.Φ n - C c * W.ΨSq n) = 0 ↔
      algebraMap R A c * ((W.baseChange A).ΨSq n).eval x = ((W.baseChange A).Φ n).eval x := by
  rw [map_sub, sub_eq_zero, eq_comm]
  simp [baseChange, eval_map_algebraMap]
theorem isInteger_of_mul_eval_ΨSq_eq_eval_Φ [IsIntegrallyClosedIn R A] (n : ℤ)
    {x x' : A} (hx' : IsLocalization.IsInteger R x')
    (hid : x' * ((W.baseChange A).ΨSq n).eval x = ((W.baseChange A).Φ n).eval x) :
    IsLocalization.IsInteger R x := by
  obtain ⟨c, rfl⟩ := RingHom.mem_rangeS.mp hx'
  exact RingHom.mem_rangeS.mpr <| IsIntegrallyClosedIn.isIntegral_iff.mp
    ⟨_, W.monic_Φ_sub_C_mul_ΨSq n c, W.aeval_Φ_sub_C_mul_ΨSq_eq_zero_iff.mpr hid⟩
end Root
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
section
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace TauCeti
variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
namespace Isogeny
private theorem isIntegralElem_genericX [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    RingHom.IsIntegralElem (mulByIntPullback W hn).toRingHom W.genericX := by
  let _ : Algebra W.CoordinateRing W.FunctionField :=
    (mulByIntPullback W hn).toRingHom.toAlgebra
  have hmap : (algebraMap W.CoordinateRing W.FunctionField).comp
      (algebraMap F W.CoordinateRing) = algebraMap F W.FunctionField := by
    ext x; rw [RingHom.algebraMap_toAlgebra]; exact (mulByIntPullback W hn).commutes x
  refine ⟨(W.map (algebraMap F W.CoordinateRing)).Φ n -
      C (AdjoinRoot.of W.polynomial X) * (W.map (algebraMap F W.CoordinateRing)).ΨSq n,
    WeierstrassCurve.monic_Φ_sub_C_mul_ΨSq _ n _, ?_⟩
  refine (WeierstrassCurve.aeval_Φ_sub_C_mul_ΨSq_eq_zero_iff _).mpr ?_
  have hx : algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial X) =
      mulByIntX W n := mulByIntPullback_X W hn
  simp only [hx, WeierstrassCurve.baseChange, WeierstrassCurve.map_Φ,
    WeierstrassCurve.map_ΨSq, Polynomial.map_map, hmap, ← eval₂_eq_eval_map, ← aeval_def]
  exact mulByIntX_mul_aeval_ΨSq W n hn
theorem mapsInfinity_mulByIntPullback [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntPullback W hn).MapsInfinity :=
  (CoordinatePullback.mapsInfinity_iff_isIntegralElem_genericX _).2
    (isIntegralElem_genericX W hn)
noncomputable def mulByIntIsogeny [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    TauCeti.Isogeny W W where
  pullback := mulByIntPullback W hn
  mapsInfinity := mapsInfinity_mulByIntPullback W hn
@[simp]
theorem mulByIntIsogeny_pullback [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).pullback = mulByIntPullback W hn :=
  (rfl)
@[simp]
theorem map_mulByIntIsogeny_genericPoint [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    Point.map (mulByIntIsogeny W hn).fieldPullback W.genericPoint = n • W.genericPoint := by
  rw [← tautologicalPoint_eq_map_genericPoint, mulByIntIsogeny_pullback,
    tautologicalPoint_mulByIntPullback]
noncomputable abbrev mulByIntIsogenyOfNeZero [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    TauCeti.Isogeny W W :=
  mulByIntIsogeny W (psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn)
@[simp]
theorem fieldPullback_mulByIntIsogeny_genericX [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).fieldPullback W.genericX = mulByIntX W n := by
  rw [WeierstrassCurve.Affine.genericX_def, fieldPullback_algebraMap, mulByIntIsogeny_pullback]
  exact mulByIntPullback_X W hn
@[simp]
theorem fieldPullback_mulByIntIsogeny_genericY [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).fieldPullback W.genericY = mulByIntY W n := by
  rw [WeierstrassCurve.Affine.genericY_def, fieldPullback_algebraMap, mulByIntIsogeny_pullback]
  exact mulByIntPullback_Y W hn
theorem mulByIntX_sub_algebraMap_ne_zero [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) (x : F) :
    mulByIntX W n - algebraMap F W.FunctionField x ≠ 0 := by
  rw [sub_ne_zero]
  intro heq
  refine W.genericX_ne_algebraMap x ((mulByIntIsogeny W hn).fieldPullback.toRingHom.injective ?_)
  calc (mulByIntIsogeny W hn).fieldPullback.toRingHom W.genericX
      = mulByIntX W n := fieldPullback_mulByIntIsogeny_genericX W hn
    _ = algebraMap F W.FunctionField x := heq
    _ = (mulByIntIsogeny W hn).fieldPullback.toRingHom (algebraMap F W.FunctionField x) :=
        ((mulByIntIsogeny W hn).fieldPullback.commutes x).symm
end Isogeny
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
theorem mem_ker_mulByIntIsogeny_iff {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    {P : (W⁄F).toAffine.Point} :
    P ∈ (mulByIntIsogeny W hn).ker ↔ n • P = 0 := by
  rw [mem_ker_iff_map_tautologicalPoint_eq, mulByIntIsogeny_pullback,
    tautologicalPoint_mulByIntPullback,
    map_zsmul, map_translation_genericPoint, translatedGenericPoint_def]
  have hsmul : n • (W.genericPoint + Point.baseChange (W' := W) F W.FunctionField P) =
      n • W.genericPoint + n • Point.baseChange (W' := W) F W.FunctionField P :=
    zsmul_add _ _ _
  have hzero : n • Point.baseChange (W' := W) F W.FunctionField P =
      Point.baseChange (W' := W) F W.FunctionField (n • P) := (map_zsmul _ _ _).symm
  rw [hsmul, hzero]
  constructor
  · intro h
    refine Point.map_injective (W' := W) (f := Algebra.ofId F W.FunctionField) ?_
    rw [map_zero]
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro h
    rw [h, map_zero, add_zero]
theorem mem_ker_mulByIntIsogenyOfNeZero_iff {n : ℤ} (hn : n ≠ 0)
    {P : (W⁄F).toAffine.Point} :
    P ∈ (mulByIntIsogenyOfNeZero W hn).ker ↔ n • P = 0 := by
  simpa only [mulByIntIsogenyOfNeZero] using mem_ker_mulByIntIsogeny_iff W _
theorem ker_mulByIntIsogeny_eq_torsionBy {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).ker = AddSubgroup.torsionBy (W⁄F).toAffine.Point n := by
  ext P
  rw [mem_ker_mulByIntIsogeny_iff]
  exact (Submodule.mem_torsionBy_iff _ _).symm
noncomputable instance kerZModModule {n : ℕ} (hn : (n : ℤ) ≠ 0) :
    Module (ZMod n) (mulByIntIsogenyOfNeZero W hn).ker :=
  ker_mulByIntIsogeny_eq_torsionBy W _ ▸ AddSubgroup.torsionBy.zmodModule
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.PrimeKernel
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
variable {l : ℕ} [hl : Fact l.Prime]
variable (l) in
noncomputable abbrev mulByPrimeIsogeny : Isogeny W W :=
  mulByIntIsogenyOfNeZero W (Int.natCast_ne_zero.mpr hl.out.ne_zero)
theorem ker_mulByPrimeIsogeny_eq_torsionBy :
    (mulByPrimeIsogeny W l).ker = AddSubgroup.torsionBy (W⁄F).toAffine.Point (l : ℤ) :=
  ker_mulByIntIsogeny_eq_torsionBy W _
end TauCeti.Isogeny
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
section
section
open Polynomial
namespace WeierstrassCurve
variable {F : Type*} [Field F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
  {Ω : Type*} [Field Ω] [Algebra F Ω]
theorem mem_range_x_of_zsmul_eq_zero_of_isAlgClosed {n : ℤ} (hn : n ≠ 0) {x y : Ω}
    (hns : (W.baseChange Ω).toAffine.Nonsingular x y)
    (htors : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0) :
    x ∈ Set.range (algebraMap F Ω) :=
  (isIntegral_x_of_zsmul_eq_zero W hn hns htors).mem_range_algebraMap_of_minpoly_splits
    (by simpa using IsAlgClosed.splits (minpoly F x))
theorem mem_range_baseChange_of_zsmul_eq_zero_of_isAlgClosed [DecidableEq F] [DecidableEq Ω] {n : ℤ}
    (hn : n ≠ 0)
    {P : (W.baseChange Ω).toAffine.Point} (h : n • P = 0) :
    P ∈ Set.range (Affine.Point.baseChange (W' := W) F Ω) := by
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨0, Affine.Point.map_zero _⟩
  · have hJac : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0 := by
      have h' := congrArg (Jacobian.Point.toAffineAddEquiv (W.baseChange Ω)).symm h
      rw [map_zsmul, map_zero] at h'
      simpa using h'
    obtain ⟨x₀, hx₀⟩ := W.mem_range_x_of_zsmul_eq_zero_of_isAlgClosed hn hns hJac
    obtain ⟨y₀, hy₀⟩ := W.mem_range_y_of_equation_of_mem_range_x hns.left hx₀
    subst hx₀
    subst hy₀
    refine ⟨Affine.Point.some x₀ y₀ ((W.toAffine.baseChange_nonsingular
      (f := Algebra.ofId F Ω) (FaithfulSMul.algebraMap_injective F Ω) x₀ y₀).mp hns), ?_⟩
    rw [Affine.Point.map_some]
    simp only [Algebra.ofId_apply]
theorem torsionBy_baseChange_eq_bot_iff_of_isAlgClosed [DecidableEq F] [DecidableEq Ω] {n : ℤ}
    (hn : n ≠ 0) :
    AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point n = ⊥ ↔
      AddSubgroup.torsionBy W.toAffine.Point n = ⊥ := by
  let e := Affine.Point.equivBaseChangeSelf W.toAffine
  let φ := Affine.Point.baseChange (W' := W) F Ω
  have hφ : Function.Injective φ := Affine.Point.map_injective _
  simp only [AddSubgroup.eq_bot_iff_forall, Submodule.mem_toAddSubgroup,
    Submodule.mem_torsionBy_iff]
  refine ⟨fun h P hP ↦ e.injective (hφ ?_), fun h Q hQ ↦ ?_⟩
  · rw [map_zero, map_zero]
    exact h (φ (e P)) (by rw [← map_zsmul, ← map_zsmul, hP, map_zero, map_zero])
  · obtain ⟨P, rfl⟩ := W.mem_range_baseChange_of_zsmul_eq_zero_of_isAlgClosed hn hQ
    have hnP : n • P = 0 := hφ (by rwa [map_zsmul, map_zero])
    have hP : e.symm P = 0 := h (e.symm P) (by rw [← map_zsmul, hnP, map_zero])
    rw [← e.apply_symm_apply P, hP, map_zero, map_zero]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY
section
section
open Polynomial
open scoped Polynomial.Bivariate RatFunc
namespace WeierstrassCurve.Affine
variable {F : Type*} [CommRing F] [IsDomain F] (W' : WeierstrassCurve.Affine F)
  (L : Type*) [Field L] [Algebra F[X] L] [Algebra L W'.FunctionField]
  [IsScalarTower F[X] L W'.FunctionField]
theorem algebraMap_mem_adjoin_genericY (w : W'.CoordinateRing) :
    algebraMap W'.CoordinateRing W'.FunctionField w ∈
      IntermediateField.adjoin L {W'.genericY} := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq w
  have hbase : ∀ r : F[X], algebraMap F[X] W'.FunctionField r ∈
      IntermediateField.adjoin L {W'.genericY} := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F[X] L W'.FunctionField]
    exact IntermediateField.algebraMap_mem _ _
  rw [map_add, algebraMap_smul_eq_mul, algebraMap_smul_eq_mul, map_one, mul_one]
  exact add_mem (hbase p)
    (mul_mem (hbase q) (IntermediateField.subset_adjoin _ _ (genericY_def W').symm))
theorem adjoin_genericY_eq_top :
    IntermediateField.adjoin L {W'.genericY} = ⊤ := by
  refine top_le_iff.1 fun z _ ↦ ?_
  have hz : z ∈ Subfield.closure
      (Set.range (algebraMap W'.CoordinateRing W'.FunctionField)) := by
    rw [IsFractionRing.closure_range_algebraMap W'.CoordinateRing]
    trivial
  refine Subfield.closure_le.2 ?_ hz
  rintro _ ⟨w, rfl⟩
  exact algebraMap_mem_adjoin_genericY W' L w
section Minpoly
variable (L : Type*) [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  [Algebra L W'.FunctionField] [IsScalarTower F[X] L W'.FunctionField]
@[simp]
theorem minpoly_genericY : minpoly L (genericY W') = W'.polynomial.map (algebraMap F[X] L) := by
  have hdeg : (minpoly L (genericY W')).natDegree = 2 := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq L (genericY W')).1
      (adjoin_genericY_eq_top W' L)]
    exact finrank_functionField W' L
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (isIntegral_genericY W' L)) (W'.monic_polynomial.map _)
    (minpoly.dvd L _ ((Polynomial.aeval_map_algebraMap _ _ _).trans
      (aeval_genericY_polynomial W'))) ?_).symm
  rw [hdeg, W'.monic_polynomial.natDegree_map, natDegree_polynomial]
end Minpoly
section Constants
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
open IntermediateField in
theorem adjoin_genericX_genericY_eq_top : K⟮W.genericX, W.genericY⟯ = ⊤ := by
  refine top_le_iff.1 fun z _ ↦ ?_
  have hz : z ∈ Subfield.closure
      (Set.range (algebraMap W.CoordinateRing W.FunctionField)) := by
    rw [IsFractionRing.closure_range_algebraMap W.CoordinateRing]
    trivial
  refine Subfield.closure_le.2 ?_ hz
  rintro _ ⟨w, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin K _
    (algebraMap_mem_adjoin_genericX_genericY W w)
open IntermediateField in
theorem fieldRange_eq_adjoin_genericX_genericY {L : Type*} [Field L] [Algebra K L]
    (f : W.FunctionField →ₐ[K] L) : f.fieldRange = K⟮f W.genericX, f W.genericY⟯ := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 (Set.pair_subset ⟨_, rfl⟩ ⟨_, rfl⟩))
  rintro _ ⟨z, rfl⟩
  have hz : f z ∈ K⟮W.genericX, W.genericY⟯.map f :=
    ⟨z, by rw [adjoin_genericX_genericY_eq_top]; trivial, rfl⟩
  rwa [IntermediateField.adjoin_map, Set.image_pair] at hz
theorem fieldRange_eq_adjoin_range_pow {W' : WeierstrassCurve.Affine K} {q : ℕ}
    (f : W'.FunctionField →ₐ[K] W.FunctionField)
    (hx : f W'.genericX = W.genericX ^ q) (hy : f W'.genericY = W.genericY ^ q)
    (h : ∀ z : W.FunctionField, z ^ q ∈ f.fieldRange) :
    f.fieldRange = IntermediateField.adjoin K (Set.range fun z : W.FunctionField ↦ z ^ q) := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
  · rw [fieldRange_eq_adjoin_genericX_genericY, IntermediateField.adjoin_le_iff, hx, hy]
    exact Set.pair_subset (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  · rintro _ ⟨z, rfl⟩
    exact h z
end Constants
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Separable
section
open Polynomial
section
namespace WeierstrassCurve.Affine
section Field
variable {F : Type*} [CommRing F] [IsDomain F] (W : WeierstrassCurve.Affine F)
  (L : Type*) [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  [Algebra L W.FunctionField] [IsScalarTower F[X] L W.FunctionField]
theorem isSeparable_genericY_iff : IsSeparable L (genericY W) ↔ W.polynomialY ≠ 0 := by
  have hirr : Irreducible (minpoly L (genericY W)) := minpoly.irreducible (isIntegral_genericY W L)
  rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero hirr, minpoly_genericY W L,
    derivative_map, derivative_polynomial, Ne, Ne,
    Polynomial.map_eq_zero_iff (IsFractionRing.injective F[X] L)]
theorem isSeparable_functionField_iff :
    Algebra.IsSeparable L W.FunctionField ↔ W.polynomialY ≠ 0 := by
  refine ⟨fun _ => (isSeparable_genericY_iff W L).1 (Algebra.IsSeparable.isSeparable L _),
    fun hY => ?_⟩
  exact (IntermediateField.isSeparable_top L W.FunctionField).1 <| adjoin_genericY_eq_top W L ▸
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L W.FunctionField).2
      ((isSeparable_genericY_iff W L).2 hY)
instance isSeparable_functionField [W.IsElliptic] : Algebra.IsSeparable L W.FunctionField :=
  (isSeparable_functionField_iff W L).2 (polynomialY_ne_zero W.isUnit_Δ.ne_zero)
end Field
end WeierstrassCurve.Affine
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Separating
section
section
open Polynomial
open scoped IntermediateField RatFunc nonZeroDivisors
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (E : WeierstrassCurve.Affine F)
instance isSeparable_adjoin_genericX [E.IsElliptic] :
    Algebra.IsSeparable F⟮genericX E⟯ E.FunctionField :=
  Algebra.IsSeparable.of_equiv_equiv
    (RatFunc.algEquivOfTranscendental (genericX E) (transcendental_genericX E)).toRingEquiv
    (RingEquiv.refl E.FunctionField)
    (IsLocalization.ringHom_ext (F[X])⁰ (RingHom.ext fun q => by
      simp [RatFunc.algEquivOfTranscendental_algebraMap, ← IsScalarTower.algebraMap_apply,
        algebraMap_eq_aeval_genericX, IntermediateField.algebraMap_apply]))
end WeierstrassCurve.Affine
end
end

-- TauCeti.FieldTheory.Separable.GeometricallyReduced
section
section
open scoped TensorProduct
namespace TauCeti
variable {k : Type*} [Field k]
theorem linearIndepOn_pow_of_isGeometricallyReduced {A : Type*} [CommRing A] [Algebra k A]
    (p : ℕ) [ExpChar k p] [Algebra.IsGeometricallyReduced k A] {s : Set A}
    (hs : LinearIndepOn k id s) : LinearIndepOn k (· ^ p) s := by
  classical
  let K := AlgebraicClosure k
  have hroot (c : k) : ∃ d : K, d ^ p = algebraMap k K c :=
    IsAlgClosed.exists_pow_nat_eq _ (expChar_pos k p)
  let g : k → K := fun c ↦ (hroot c).choose
  have hg (c : k) : g c ^ p = algebraMap k K c := (hroot c).choose_spec
  have hg0 : g 0 = 0 := by
    simpa [(expChar_pos k p).ne'] using hg 0
  have hs' : LinearIndepOn K (fun a : A ↦ (1 : K) ⊗ₜ[k] a) s :=
    Module.Flat.linearIndependent_one_tmul hs
  rw [linearIndepOn_iff] at hs' ⊢
  intro l hl hl0
  let l' : A →₀ K := l.mapRange g hg0
  have hsum : Finsupp.linearCombination K (fun a : A ↦ (1 : K) ⊗ₜ[k] a) l' =
      ∑ a ∈ l.support, g (l a) ⊗ₜ[k] a := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, TensorProduct.smul_tmul']
  have hzero : ∑ a ∈ l.support, g (l a) ⊗ₜ[k] a = 0 := by
    rcases subsingleton_or_nontrivial (K ⊗[k] A) with _ | _
    · exact Subsingleton.elim _ _
    have := expChar_of_injective_algebraMap (algebraMap k (K ⊗[k] A)).injective p
    refine IsReduced.eq_zero _ ⟨p, ?_⟩
    rw [sum_pow_char]
    simp_rw [Algebra.TensorProduct.tmul_pow, hg, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl0
    rw [← TensorProduct.tmul_sum, hl0, TensorProduct.tmul_zero]
  have hl'0 : l' = 0 := by
    refine hs' l' ?_ (hsum.trans hzero)
    rw [Finsupp.mem_supported] at hl ⊢
    exact (Finset.coe_subset.2 Finsupp.support_mapRange).trans hl
  ext a
  have ha : g (l a) = 0 := by simpa [l'] using congr($hl'0 a)
  have := hg (l a)
  rw [ha, zero_pow (expChar_pos k p).ne', eq_comm, map_eq_zero] at this
  simpa using this
variable (k) (K : Type*) [Field K] [Algebra k K]
theorem exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyReduced k K] :
    ∃ s : Finset K, IsTranscendenceBasis k ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set K)) K := by
  obtain _ | ⟨p, ⟨hp⟩, _⟩ := CharP.exists' k
  · exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  · have : ExpChar k p := .prime hp
    exact exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp
      fun _ hs ↦ linearIndepOn_pow_of_isGeometricallyReduced p hs
end TauCeti
end
end

-- TauCeti.FieldTheory.Separable.TranscendenceDegreeOne
section
section
noncomputable section
open IntermediateField
open scoped IntermediateField
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
private theorem exists_transcendental_and_isSeparable_adjoin_of_finset
    (htr : Algebra.trdeg k F = 1) {s : Finset F} (hs : IsTranscendenceBasis k ((↑) : s → F))
    (hsep : Algebra.IsSeparable (adjoin k (s : Set F)) F) :
    ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  have hcard : s.card = 1 := by
    have h := hs.cardinalMk_eq_trdeg.trans htr
    have h' : (s.card : Cardinal.{v}) = (1 : Cardinal.{v}) := by
      simpa only [Cardinal.mk_fintype, Fintype.card_coe] using h
    exact Nat.cast_injective h'
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨x, hs.1.transcendental ⟨x, by simp⟩, ?_⟩
  rw [Finset.coe_singleton] at hsep
  exact hsep
theorem exists_transcendental_and_isSeparable_adjoin_of_perfectField
    [PerfectField k] [Algebra.EssFiniteType k F] (htr : Algebra.trdeg k F = 1) :
    ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F :=
  have ⟨_, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  exists_transcendental_and_isSeparable_adjoin_of_finset htr hs hsep
theorem exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
    [Algebra.EssFiniteType k F] [Algebra.IsGeometricallyReduced k F]
    (htr : Algebra.trdeg k F = 1) :
    ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F :=
  have ⟨_, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced k F
  exists_transcendental_and_isSeparable_adjoin_of_finset htr hs hsep
theorem not_isSeparable_adjoin_of_pow_mem (q : ℕ) [ExpChar k q] {α : F}
    (hα : α ∉ (algebraMap k F).range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k F).range)
    {x : F} (hx : Transcendental k x) : ¬ Algebra.IsSeparable k⟮x⟯ F := by
  intro hsep
  have := expChar_of_injective_algebraMap (algebraMap k k⟮x⟯).injective q
  obtain ⟨c, hc⟩ := hn
  have hmem : α ∈ perfectClosure k⟮x⟯ F := by
    rw [mem_perfectClosure_iff_pow_mem q]
    exact ⟨n, algebraMap k k⟮x⟯ c, by rw [← IsScalarTower.algebraMap_apply, hc]⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hmem
  obtain ⟨β, rfl⟩ := hmem
  have hβ : IsAlgebraic k β := by
    refine (isAlgebraic_algebraMap_iff (algebraMap k⟮x⟯ F).injective).mp
      (IsAlgebraic.of_pow (n := q ^ n) (pow_pos (expChar_pos k q) n) ?_)
    rw [← hc]
    exact isAlgebraic_algebraMap c
  have := hx.isIntegrallyClosedIn_adjoin
  obtain ⟨d, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hβ.isIntegral
  exact hα ⟨d, (IsScalarTower.algebraMap_apply k k⟮x⟯ F d).symm⟩
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.SeparablyGenerated
section
section
noncomputable section
open scoped IntermediateField
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace IsFunctionField
theorem exists_transcendental_and_isSeparable_adjoin_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) :
    ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  let : Algebra.EssFiniteType k F := hF.essFiniteType
  exact TauCeti.exists_transcendental_and_isSeparable_adjoin_of_perfectField hF.trdeg_eq_one
theorem exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F) :
    ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  let : Algebra.EssFiniteType k F := hF.essFiniteType
  exact TauCeti.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
    hF.trdeg_eq_one
end IsFunctionField
end TauCeti
end
end
end

-- TauCeti.RingTheory.Kaehler.BaseChange
section
section
noncomputable section
open Module
namespace TauCeti
variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]
theorem subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top :
    Subsingleton Ω[B⁄A] ↔ (KaehlerDifferential.mapBaseChange R A B).range = ⊤ := by
  rw [KaehlerDifferential.range_mapBaseChange, LinearMap.ker_eq_top]
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := KaehlerDifferential.map_surjective R A B x
  obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective R A B y
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
theorem range_mapBaseChange_eq_span_singleton (ω : Ω[A⁄R])
    (hω : Submodule.span A {ω} = ⊤) :
    (KaehlerDifferential.mapBaseChange R A B).range =
      Submodule.span B {KaehlerDifferential.map R R A B ω} := by
  refine le_antisymm ?_ ?_
  · rintro v ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul b η =>
      obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff A ω).mp hω η
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_of_tower_mem _ _
        (Submodule.mem_span_singleton_self _))
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨1 ⊗ₜ ω, by rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]⟩
theorem span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (hfin : finrank K V = 1) (v : V) :
    Submodule.span K {v} = ⊤ ↔ v ≠ 0 := by
  constructor
  · intro hspan hv
    subst v
    rw [Submodule.span_zero_singleton] at hspan
    have hzero (w : V) : w = 0 :=
      (Submodule.mem_bot _).mp (hspan ▸ Submodule.mem_top)
    let _ : Subsingleton V := ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
    exact Nat.one_ne_zero (hfin.symm.trans Module.finrank_zero_of_subsingleton)
  · exact fun hv ↦ (finrank_eq_one_iff_of_ne_zero v hv).mp hfin
end TauCeti
end
end
end

-- TauCeti.RingTheory.Localization.Ideal
section
section
open scoped Pointwise
namespace Ideal
theorem map_eq_span_singleton_of_isUnit {B B' : Type*} [CommSemiring B] [CommSemiring B']
    (f : B →+* B') {I : Ideal B} {r t : B} (ht : t ∈ I) (h : r • I ≤ Ideal.span {t})
    (hr : IsUnit (f r)) :
    I.map f = Ideal.span {f t} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun i hi ↦ ?_) ?_
  · obtain ⟨b, hb⟩ :=
      Ideal.mem_span_singleton'.mp (h (Submodule.smul_mem_pointwise_smul i r I hi))
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hr, ← map_mul, ← smul_eq_mul, ← hb,
      map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ht
theorem map_algebraMap_away_eq_span_singleton {B B' : Type*} [CommSemiring B]
    [CommSemiring B'] [Algebra B B'] {I : Ideal B} {r t : B} [IsLocalization.Away r B']
    (ht : t ∈ I) (h : r • I ≤ Ideal.span {t}) :
    I.map (algebraMap B B') = Ideal.span {algebraMap B B' t} :=
  map_eq_span_singleton_of_isUnit (algebraMap B B') ht h
    (IsLocalization.Away.algebraMap_isUnit (S := B') r)
variable {A : Type*} [CommRing A]
theorem exists_notMem_smul_le_span_singleton_of_map_eq [IsNoetherianRing A] {P : Ideal A}
    [P.IsPrime] (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.AtPrime S P] {q : Ideal A}
    {a : A} (hq : q.map (algebraMap A S) = span {algebraMap A S a})
    (hreg : IsSMulRegular S (algebraMap A S a)) :
    ∃ r ∉ P, r • q ≤ span {a} ∧ ∀ b, a * b = 0 → r * b = 0 := by
  have key (M : Type _) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (h : ∀ m : M, ∃ r ∉ P, r • m = 0) : ∃ r ∉ P, ∀ m : M, r • m = 0 := by
    have hP := (Module.notMem_support_iff' (p := ⟨P, inferInstance⟩)).mpr h
    rw [Module.mem_support_iff_of_finite, IsConcreteLE.not_le_iff_exists] at hP
    obtain ⟨r, hr, hrP⟩ := hP
    exact ⟨r, hrP, Module.mem_annihilator.mp hr⟩
  obtain ⟨r₁, hr₁P, hr₁⟩ := key (q ⧸ Submodule.comap q.subtype (span {a})) <| by
    intro m
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hb' := mem_map_of_mem (algebraMap A S) hb
    rw [hq, ← Set.image_singleton, ← map_span,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hb'
    obtain ⟨u, hu, hub⟩ := hb'
    refine ⟨u, hu, ?_⟩
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, SetLike.val_smul, smul_eq_mul]
  obtain ⟨r₂, hr₂P, hr₂⟩ := key (span {a}).annihilator <| by
    rintro ⟨b, hb⟩
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hb
    have hb' : algebraMap A S b = 0 := isSMulRegular_iff_right_eq_zero_of_smul.mp hreg _ <| by
      rw [smul_eq_mul, ← map_mul, mul_comm a b, hb, map_zero]
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl S b).mp hb'
    exact ⟨u, u.2, Subtype.ext hu⟩
  refine ⟨r₁ * r₂, fun h ↦ (‹P.IsPrime›.mem_or_mem h).elim hr₁P hr₂P, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have := hr₁ (Submodule.Quotient.mk ⟨b, hb⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, SetLike.val_smul, smul_eq_mul] at this
    rw [smul_eq_mul, mul_comm r₁, mul_assoc]
    exact mul_mem_left _ _ this
  · have h₂ : r₂ * b = 0 := by
      simpa using congrArg Subtype.val (hr₂ ⟨b, by
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm, hb]⟩)
    rw [mul_assoc, h₂, mul_zero]
end Ideal
namespace IsLocalization.Away
variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] (r : R)
  [IsLocalization.Away r S]
theorem algebraMap_mem_map_algebraMap_iff (I : Ideal R) (x : R) :
    algebraMap R S x ∈ I.map (algebraMap R S) ↔ ∃ n : ℕ, r ^ n * x ∈ I := by
  simp [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r),
    Submonoid.mem_powers_iff]
end IsLocalization.Away
end
end

-- TauCeti.RingTheory.Polynomial.Ideal
section
section
namespace Ideal
open Polynomial
variable {R : Type*} [CommRing R]
theorem inf_eq_comap_C (I J : Ideal R) :
    I ⊓ J = (span {X} * I.map C ⊔ span {1 - X} * J.map C).comap (C : R →+* R[X]) := by
  have heval (r : R) : (evalRingHom r).comp (C : R →+* R[X]) = RingHom.id R := by
    simpa only [evalRingHom] using eval₂RingHom_comp_C (RingHom.id R) r
  apply le_antisymm
  · intro x hx
    have hI := mul_mem_mul (subset_span (Set.mem_singleton X)) (mem_map_of_mem C hx.1)
    have hJ := mul_mem_mul (subset_span (Set.mem_singleton (1 - X))) (mem_map_of_mem C hx.2)
    have hsum := add_mem (mem_sup_left hI) (mem_sup_right hJ)
    simpa [mem_comap, sub_mul] using hsum
  · intro x hx
    constructor
    · have h := mem_map_of_mem (evalRingHom (1 : R)) (mem_comap.mp hx)
      simpa [map_sup, Ideal.map_mul, map_span, map_map, heval] using h
    · have h := mem_map_of_mem (evalRingHom (0 : R)) (mem_comap.mp hx)
      simpa [map_sup, Ideal.map_mul, map_span, map_map, heval] using h
theorem span_inf_span_eq_comap_C (s t : Set R) :
    span s ⊓ span t =
      (span ((fun f ↦ X * C f) '' s ∪ (fun g ↦ (1 - X) * C g) '' t)).comap
        (C : R →+* R[X]) := by
  rw [inf_eq_comap_C, map_span, map_span, span_mul_span, span_mul_span, ← span_union]
  simp only [Set.singleton_mul, Set.image_image]
theorem mem_comap_C_map_C_sup_span_C_mul_X_sub_one_iff {I : Ideal R} {r x : R} :
    x ∈ (I.map C ⊔ span {C r * X - 1}).comap (C : R →+* R[X]) ↔ ∃ n : ℕ, r ^ n * x ∈ I := by
  have := IsLocalization.adjoin_inv r
  let π := AdjoinRoot.mk (C r * X - 1)
  have hJ : I.map C ⊔ span {C r * X - 1} = ((I.map C).map π).comap π := by
    rw [comap_map_of_surjective _ AdjoinRoot.mk_surjective, ← RingHom.ker_eq_comap_bot]
    congr 1
    ext g
    rw [RingHom.mem_ker, AdjoinRoot.mk_eq_zero, mem_span_singleton]
  have hπC : π.comp C = algebraMap R (AdjoinRoot (C r * X - 1)) := by
    ext x
    simp [π, AdjoinRoot.algebraMap_eq]
  rw [hJ, comap_comap, map_map, hπC, mem_comap,
    IsLocalization.Away.algebraMap_mem_map_algebraMap_iff r]
theorem comap_C_map_C_sup_span_C_mul_X_sub_one (I : Ideal R) (r : R) (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization.Away r S] :
    (I.map C ⊔ span {C r * X - 1}).comap (C : R →+* R[X]) =
      (I.map (algebraMap R S)).comap (algebraMap R S) := by
  ext x
  rw [mem_comap_C_map_C_sup_span_C_mul_X_sub_one_iff, mem_comap,
    IsLocalization.Away.algebraMap_mem_map_algebraMap_iff r]
end Ideal
end
end
