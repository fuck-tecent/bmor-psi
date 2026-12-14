import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book042AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book043Ramification

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainTransferFrobeniusGeometry
section
universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology
open CategoryTheory

noncomputable section

open scoped BigOperators
open MulAction

section transferFrobeniusGeometry

variable {G : Type u} [Group G] [TopologicalSpace G]

noncomputable def transferNormNaturalityIntermediateAbsoluteEquiv
    (K K' : ClosedSubgroup G)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup) :
    K'.toSubgroup ≃* extensionSubgroup K K' hK'K :=
  MulEquiv.ofBijective
    ((Subgroup.inclusion hK'K).codRestrict
      (extensionSubgroup K K' hK'K) (fun k' => k'.2))
    ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h), by
      rintro ⟨k, hk'⟩
      let k' : K'.toSubgroup := ⟨k.1, hk'⟩
      exact ⟨k', Subtype.ext rfl⟩⟩

@[simp]
theorem transferNormNaturalityIntermediateAbsoluteEquiv_apply
    (K K' : ClosedSubgroup G)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (k' : K'.toSubgroup) :
    ((transferNormNaturalityIntermediateAbsoluteEquiv K K' hK'K k').1 : G) = k'.1 :=
  rfl

theorem transferNormNaturality_intermediateExtension_normal
    (K K' L : ClosedSubgroup G)
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L (hLK'.trans hK'K)).Normal] :
    (extensionSubgroup K' L hLK').Normal := by
  have hcomap : extensionSubgroup K' L hLK' =
      (extensionSubgroup K L (hLK'.trans hK'K)).comap
        (Subgroup.inclusion hK'K) := by
    ext k'
    rw [Subgroup.mem_comap, mem_extensionSubgroup_iff,
      mem_extensionSubgroup_iff]
    rfl
  rw [hcomap]
  exact hLnormal.comap (Subgroup.inclusion hK'K)

namespace DegreeData

theorem transferNormNaturalityFrobeniusTowerMap_injective
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    Function.Injective
      (D.finiteReciprocityNaturalityFrobeniusTowerMap
        E.base.field E.field.field L L
        (hL.trans E.below) hL E.below le_rfl) := by
  intro x y
  refine QuotientGroup.induction_on x ?_
  intro k'
  refine QuotientGroup.induction_on y ?_
  intro l' h
  apply QuotientGroup.eq.mpr
  have hmem :
      (Subgroup.inclusion E.below k')⁻¹ * Subgroup.inclusion E.below l' ∈
        D.extensionInertiaWithin E.base.field L (hL.trans E.below) :=
    QuotientGroup.eq.mp h
  constructor
  · apply (mem_extensionSubgroup_iff E.field.field L hL (k'⁻¹ * l')).2
    have hG := (mem_extensionSubgroup_iff E.base.field L
      (hL.trans E.below)
      ((Subgroup.inclusion E.below k')⁻¹ *
        Subgroup.inclusion E.below l')).1 hmem.1
    simpa using hG
  · have hI := hmem.2
    change D.degree (((Subgroup.inclusion E.below k')⁻¹ *
      Subgroup.inclusion E.below l' : E.base.field.toSubgroup) : G) = 1 at hI
    change D.degree ((k'⁻¹ * l' : E.field.field.toSubgroup) : G) = 1
    exact hI

def transferNormNaturalityFrobeniusIntermediateSubgroup
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    Subgroup (E.base.field.toSubgroup ⧸
      D.extensionInertiaWithin E.base.field L (hL.trans E.below)) :=
  (D.finiteReciprocityNaturalityFrobeniusTowerMap
    E.base.field E.field.field L L
    (hL.trans E.below) hL E.below le_rfl).range

theorem transferNormNaturalityFrobeniusIntermediateSubgroup_eq_map
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL =
      (extensionSubgroup E.base.field E.field.field E.below).map
        (QuotientGroup.mk'
          (D.extensionInertiaWithin E.base.field L
            (hL.trans E.below))) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine QuotientGroup.induction_on x ?_
    intro k'
    refine ⟨Subgroup.inclusion E.below k', ?_, rfl⟩
    exact k'.2
  · rintro ⟨k, hk', rfl⟩
    let k' : E.field.field.toSubgroup := ⟨k.1, hk'⟩
    refine ⟨QuotientGroup.mk k', ?_⟩
    change QuotientGroup.mk (Subgroup.inclusion E.below k') =
      QuotientGroup.mk k
    rfl

noncomputable def transferNormNaturalityIntermediateToFrobeniusSubgroup
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    extensionSubgroup E.base.field E.field.field E.below →*
      D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL := by
  refine ((QuotientGroup.mk'
    (D.extensionInertiaWithin E.base.field L (hL.trans E.below))).comp
      (extensionSubgroup E.base.field E.field.field E.below).subtype).codRestrict
        (D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL) ?_
  intro m
  change QuotientGroup.mk m.1 ∈
    D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL
  rw [D.transferNormNaturalityFrobeniusIntermediateSubgroup_eq_map
    E L hL]
  exact ⟨m.1, m.2, rfl⟩

theorem transferNormNaturalityIntermediateToFrobeniusSubgroup_surjective
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    Function.Surjective
      (D.transferNormNaturalityIntermediateToFrobeniusSubgroup
        E L hL) := by
  intro h
  have hh : h.1 ∈
      (extensionSubgroup E.base.field E.field.field E.below).map
      (QuotientGroup.mk'
        (D.extensionInertiaWithin E.base.field L (hL.trans E.below))) := by
    rw [← D.transferNormNaturalityFrobeniusIntermediateSubgroup_eq_map
      E L hL]
    exact h.2
  obtain ⟨m, hm, hval⟩ := hh
  refine ⟨⟨m, hm⟩, ?_⟩
  apply Subtype.ext
  unfold transferNormNaturalityIntermediateToFrobeniusSubgroup
  simpa only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply] using hval

@[simp]
theorem transferNormNaturalityIntermediateToFrobeniusSubgroup_apply
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (m : extensionSubgroup E.base.field E.field.field E.below) :
    (D.transferNormNaturalityIntermediateToFrobeniusSubgroup
      E L hL m).1 =
        (QuotientGroup.mk m.1 : E.base.field.toSubgroup ⧸
          D.extensionInertiaWithin E.base.field L (hL.trans E.below)) := by
  rfl

theorem frobeniusFixedCosetClosureEquiv_equivariant
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (m : extensionSubgroup E.base.field E.field.field E.below)
    (x : E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
      (D.frobeniusFixedField_le E.base L (hL.trans E.below) σ)) :
    D.frobeniusFixedCosetClosureEquiv E.base L (hL.trans E.below) σ (m • x) =
      (D.transferNormNaturalityIntermediateToFrobeniusSubgroup
        E L hL m) •
        D.frobeniusFixedCosetClosureEquiv E.base L
          (hL.trans E.below) σ x := by
  refine Quotient.inductionOn' x ?_
  intro k
  change QuotientGroup.mk (QuotientGroup.mk (m.1 * k)) =
    QuotientGroup.mk
      ((D.transferNormNaturalityIntermediateToFrobeniusSubgroup
        E L hL m).1 * QuotientGroup.mk k)
  rw [D.transferNormNaturalityIntermediateToFrobeniusSubgroup_apply]
  rfl

theorem transferNormNaturalityExtensionRestriction_surjective
    (D : DegreeData G)
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    Function.Surjective (D.extensionRestriction K L hLK) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro k
  exact ⟨QuotientGroup.mk k, rfl⟩

theorem transferNormNaturalityExtensionRestriction_ker_le_intermediate
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    (D.extensionRestriction E.base.field L (hL.trans E.below)).ker ≤
      D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL := by
  rw [D.transferNormNaturalityFrobeniusIntermediateSubgroup_eq_map
    E L hL]
  intro q hq
  revert hq
  refine QuotientGroup.induction_on q ?_
  intro k hk
  change D.extensionRestriction E.base.field L (hL.trans E.below)
      (QuotientGroup.mk k) = 1 at hk
  rw [D.extensionRestriction_mk] at hk
  have hkL : k ∈
      extensionSubgroup E.base.field L (hL.trans E.below) := by
    exact QuotientGroup.eq_one_iff k |>.1 hk
  have hkK' : k ∈
      extensionSubgroup E.base.field E.field.field E.below := by
    apply (mem_extensionSubgroup_iff
      E.base.field E.field.field E.below k).2
    exact hL ((mem_extensionSubgroup_iff E.base.field L
      (hL.trans E.below) k).1 hkL)
  exact ⟨k, hkK', rfl⟩

theorem transferNormNaturalityFrobeniusIntermediateFiniteIndex
    (D : DegreeData G) [IsTopologicalGroup G]
    (R : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ R.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup R.base.field L (hL.trans R.below)).Normal]
    [hL'normal : (extensionSubgroup R.field.field L hL).Normal] :
    (D.transferNormNaturalityFrobeniusIntermediateSubgroup R L hL).FiniteIndex := by
  rw [D.transferNormNaturalityFrobeniusIntermediateSubgroup_eq_map
    R L hL]
  let I := D.extensionInertiaWithin R.base.field L (hL.trans R.below)
  let M := extensionSubgroup R.base.field R.field.field R.below
  have hIM : I ≤ M := by
    intro k hk
    apply (mem_extensionSubgroup_iff
      R.base.field R.field.field R.below k).2
    exact hL ((mem_extensionSubgroup_iff R.base.field L
      (hL.trans R.below) k).1 hk.1)
  let p := QuotientGroup.mk' I
  have hker : p.ker ≤ M := by
    simpa [p] using hIM
  let : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [Subgroup.finiteIndex_iff,
    M.index_map_eq (QuotientGroup.mk'_surjective I) hker]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem transferNormNaturalityFrobeniusIntermediate_isClosed
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    IsClosed (D.transferNormNaturalityFrobeniusIntermediateSubgroup
      E L hL : Set
        (E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
          (hL.trans E.below))) := by
  let : CompactSpace E.field.field.toSubgroup :=
    isCompact_iff_compactSpace.mp E.field.field.isClosed'.isCompact
  let : IsClosed
      (D.extensionInertiaWithin E.field.field L hL :
        Set E.field.field.toSubgroup) :=
    D.extensionInertiaWithin_isClosed E.field L hL
  let : IsClosed (D.extensionInertiaWithin E.base.field L
      (hL.trans E.below) : Set E.base.field.toSubgroup) :=
    D.extensionInertiaWithin_isClosed E.base L (hL.trans E.below)
  let f := D.finiteReciprocityNaturalityFrobeniusTowerMapContinuous
    E.base.field E.field.field L L
    (hL.trans E.below) hL E.below le_rfl
  change IsClosed (Set.range f)
  have hrange : Set.range f = Set.range f.toContinuousMap := by
    ext y
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, rfl⟩
  rw [hrange]
  simpa only [Set.image_univ] using
    (isCompact_univ.image f.continuous).isClosed

noncomputable def transferNormNaturalityTransferNormOrbitEquiv
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below)) :
    Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL)) ≃
      Quotient (orbitRel
        (extensionSubgroup E.base.field E.field.field E.below)
        (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field
          (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
          (D.frobeniusFixedField_le E.base L
            (hL.trans E.below) σ))) := by
  let P := E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
    (hL.trans E.below)
  let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL
  let M := extensionSubgroup E.base.field E.field.field E.below
  let Γ := D.frobeniusClosure E.base L (hL.trans E.below) σ
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
  let f : M →* H := D.transferNormNaturalityIntermediateToFrobeniusSubgroup
    E L hL
  let e := D.frobeniusFixedCosetClosureEquiv
    E.base L (hL.trans E.below) σ
  letI : H.FiniteIndex :=
    D.transferNormNaturalityFrobeniusIntermediateFiniteIndex E L hL
  have hHclosed : IsClosed (H : Set P) :=
    D.transferNormNaturalityFrobeniusIntermediate_isClosed E L hL
  have hΓ :
      (closedSubgroupGenerated ({σ.1} : Set P)).toSubgroup = Γ.toSubgroup := by
    simp [Γ, DegreeData.frobeniusClosure]
  let eΓ : P ⧸ (closedSubgroupGenerated ({σ.1} : Set P)).toSubgroup ≃
      P ⧸ Γ.toSubgroup := Subgroup.quotientEquivOfEq hΓ
  have heΓ (h : H)
      (x : P ⧸ (closedSubgroupGenerated ({σ.1} : Set P)).toSubgroup) :
      eΓ (h • x) = h • eΓ x := by
    refine Quotient.inductionOn' x ?_
    intro p
    rfl
  let eΓorbit := orbitQuotientEquivOfSurjectiveEquivariant
    (MonoidHom.id H) Function.surjective_id eΓ heΓ
  have hf : Function.Surjective f :=
    D.transferNormNaturalityIntermediateToFrobeniusSubgroup_surjective
      E L hL
  have he (m : M)
      (x : E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK) :
      e (m • x) = f m • e x := by
    exact D.frobeniusFixedCosetClosureEquiv_equivariant
      E L hL σ m x
  let eAction := orbitQuotientEquivOfSurjectiveEquivariant f hf e he
  exact (orbitQuotientSwapEquiv (Subgroup.zpowers σ.1) H).trans
    ((orbitQuotientClosedCyclicEquiv H hHclosed σ.1).trans
      (eΓorbit.trans eAction.symm))

@[simp]
theorem transferNormNaturalityTransferNormOrbitEquiv_mk
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (k : E.base.field.toSubgroup) :
    D.transferNormNaturalityTransferNormOrbitEquiv E L hL σ
        (Quotient.mk'' (QuotientGroup.mk
          (QuotientGroup.mk k : E.base.field.toSubgroup ⧸
            D.extensionInertiaWithin E.base.field L (hL.trans E.below)) :
          (E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
            (hL.trans E.below)) ⧸
              D.transferNormNaturalityFrobeniusIntermediateSubgroup
                E L hL)) =
      Quotient.mk'' (QuotientGroup.mk k⁻¹ :
        E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field
          (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
          (D.frobeniusFixedField_le E.base L
            (hL.trans E.below) σ)) := by
  unfold transferNormNaturalityTransferNormOrbitEquiv
  simp only [Equiv.trans_apply, orbitQuotientSwapEquiv_mk,
    orbitQuotientClosedCyclicEquiv_mk,
    orbitQuotientEquivOfSurjectiveEquivariant_mk,
    orbitQuotientEquivOfSurjectiveEquivariant_symm_mk,
    Subgroup.quotientEquivOfEq_mk]
  apply congrArg Quotient.mk''
  exact (D.frobeniusFixedCosetClosureEquiv E.base L
    (hL.trans E.below) σ).symm_apply_apply (QuotientGroup.mk k⁻¹)

theorem transferNormNaturalityTransferNormOrbitEquiv_apply
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    D.transferNormNaturalityTransferNormOrbitEquiv E L hL σ q =
      Quotient.mk'' (QuotientGroup.mk (Quotient.out q.out.out)⁻¹ :
        E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field
          (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
          (D.frobeniusFixedField_le E.base L
            (hL.trans E.below) σ)) := by
  let orbitEquiv := D.transferNormNaturalityTransferNormOrbitEquiv E L hL σ
  calc
    orbitEquiv q = orbitEquiv (Quotient.mk'' q.out) :=
      congrArg orbitEquiv (Quotient.out_eq' q).symm
    _ = orbitEquiv (Quotient.mk'' (QuotientGroup.mk q.out.out)) :=
      congrArg orbitEquiv (congrArg Quotient.mk'' (Quotient.out_eq' q.out).symm)
    _ = orbitEquiv (Quotient.mk'' (QuotientGroup.mk
        (QuotientGroup.mk (Quotient.out q.out.out)))) :=
      congrArg orbitEquiv (congrArg Quotient.mk''
        (congrArg QuotientGroup.mk (Quotient.out_eq' q.out.out).symm))
    _ = _ := D.transferNormNaturalityTransferNormOrbitEquiv_mk
      E L hL σ (Quotient.out q.out.out)

end DegreeData

end transferFrobeniusGeometry
end

end ClassFormation
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainTransferFrobenius
section
universe u

namespace ClassFormation

open KummerTheory

open CyclicCohomology

open CategoryTheory

noncomputable section

open scoped BigOperators

open MulAction

section transferFrobeniusGeometry

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Internal

private noncomputable def chosenTransferNormNaturalityNormOrbitRepresentative
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (qN : Quotient (orbitRel
      (extensionSubgroup E.base.field E.field.field E.below)
      (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field
        (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
        (D.frobeniusFixedField_le E.base L
          (hL.trans E.below) σ)))) :
    E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
      (D.frobeniusFixedField_le E.base L (hL.trans E.below) σ) :=
  let qT := (D.transferNormNaturalityTransferNormOrbitEquiv
    E L hL σ).symm qN
  QuotientGroup.mk (Quotient.out qT.out.out)⁻¹

private theorem chosenTransferNormNaturalityNormOrbitRepresentative_spec
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below)) :
    Function.LeftInverse Quotient.mk''
      (Internal.chosenTransferNormNaturalityNormOrbitRepresentative
        D E L hL σ) := by
  intro qN
  let orbitEquiv := D.transferNormNaturalityTransferNormOrbitEquiv E L hL σ
  let qT := orbitEquiv.symm qN
  change Quotient.mk'' (QuotientGroup.mk (Quotient.out qT.out.out)⁻¹) = qN
  rw [← D.transferNormNaturalityTransferNormOrbitEquiv_apply
    E L hL σ qT]
  exact orbitEquiv.apply_symm_apply qN

end Internal

end transferFrobeniusGeometry

section transferOrbitNorms

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace Internal

private theorem transferNormNaturalityNorm_eq_sum_transferOrbitRepresentatives
    (D : DegreeData G) (A : Rep ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    [hLfinite : Finite (E.base.field.toSubgroup ⧸
      extensionSubgroup E.base.field L (hL.trans E.below))]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ)) :
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
    let M := extensionSubgroup E.base.field E.field.field E.below
    let Ω := Quotient (orbitRel M
      (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK))
    let φ : Ω → E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK :=
      Internal.chosenTransferNormNaturalityNormOrbitRepresentative
        D E L hL σ
    letI : Finite (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field S hSK) :=
      D.frobeniusFixedField_finite E.base L (hL.trans E.below) σ
    letI : Fintype Ω := Fintype.ofFinite _
    letI (q : Ω) : Fintype (M ⧸ stabilizer M (φ q)) := by
      letI : Finite (orbit M (φ q)) :=
        Finite.of_injective Subtype.val Subtype.val_injective
      letI := Fintype.ofFinite (orbit M (φ q))
      exact Fintype.ofEquiv (orbit M (φ q))
        (orbitEquivQuotientStabilizer M (φ q))
    ((relativeNorm A E.base.field S hSK π :
      ambientFixedAddSubgroup A E.base.field) : A.V) =
      ∑ q : Ω, ∑ r : M ⧸ stabilizer M (φ q),
        relativeCosetAction A E.base.field S hSK π (r.out • φ q) := by
  dsimp only
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
  let M := extensionSubgroup E.base.field E.field.field E.below
  let Ω := Quotient (orbitRel M
    (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK))
  let φ : Ω → E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK :=
    Internal.chosenTransferNormNaturalityNormOrbitRepresentative
      D E L hL σ
  let : Finite (E.base.field.toSubgroup ⧸
      extensionSubgroup E.base.field S hSK) :=
    D.frobeniusFixedField_finite E.base L (hL.trans E.below) σ
  let : Fintype Ω := Fintype.ofFinite _
  let (q : Ω) : Fintype (M ⧸ stabilizer M (φ q)) := by
    letI : Finite (orbit M (φ q)) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    letI := Fintype.ofFinite (orbit M (φ q))
    exact Fintype.ofEquiv (orbit M (φ q))
      (orbitEquivQuotientStabilizer M (φ q))
  rw [relativeNorm_eq_sum_chosenOrbit_of_fintype A E.base.field S hSK M
    (Internal.chosenTransferNormNaturalityNormOrbitRepresentative_spec
      D E L hL σ) π]
  apply Fintype.sum_congr
  intro q
  apply Fintype.sum_congr
  intro r
  rw [chosenOrbitClassEquiv_symm_apply]

end Internal

end transferOrbitNorms

section transferFrobeniusFibers

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

noncomputable def transferNormNaturalityFrobeniusIntermediateEquiv
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    (E.field.field.toSubgroup ⧸
      D.extensionInertiaWithin E.field.field L hL) ≃*
      D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL :=
  MulEquiv.ofBijective
    (D.finiteReciprocityNaturalityFrobeniusTowerMap
      E.base.field E.field.field L L
      (hL.trans E.below) hL E.below le_rfl).rangeRestrict
    ⟨fun _ _ h => D.transferNormNaturalityFrobeniusTowerMap_injective
        E L hL (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩

@[simp]
theorem transferNormNaturalityFrobeniusIntermediateEquiv_mk
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (k' : E.field.field.toSubgroup) :
    (D.transferNormNaturalityFrobeniusIntermediateEquiv
      E L hL (QuotientGroup.mk k')).1 =
      QuotientGroup.mk (Subgroup.inclusion E.below k') := rfl

theorem transferNormNaturality_zHat_positive_nat_of_nsmul_eq_nat
    (f N : ℕ) (hf : 0 < f) (hN : 0 < N) (z : ZHat)
    (h : f • z = N • (1 : ZHat)) :
    ∃ n : ℕ, 0 < n ∧ z = n • (1 : ZHat) := by
  have hRange : N • (1 : ZHat) ∈
      (zHatMulNat f).toAddMonoidHom.range := by
    refine ⟨z, ?_⟩
    change f • z = N • (1 : ZHat)
    exact h
  have hKer : N • (1 : ZHat) ∈
      (zHatReduction f hf).toAddMonoidHom.ker := by
    rw [← zHatMulNat_range_eq_ker_reduction f hf]
    exact hRange
  have hmod : (N : ZMod f) = 0 := by
    change zHatReduction f hf (N • (1 : ZHat)) = 0 at hKer
    rw [map_nsmul] at hKer
    have hredOne : zHatReduction f hf (1 : ZHat) = 1 := by
      rfl
    simpa [hredOne] using hKer
  have hdiv : f ∣ N := (ZMod.natCast_eq_zero_iff N f).1 hmod
  let n := N / f
  have hN_eq : N = f * n := (Nat.mul_div_cancel' hdiv).symm
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hN hdiv) hf
  refine ⟨n, hn, ?_⟩
  apply zHatMulNat_injective hf
  change f • z = f • (n • (1 : ZHat))
  rw [h, smul_smul, ← hN_eq]

noncomputable def transferNormNaturalityFrobeniusTransferTerm
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL := by
  let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL
  exact ⟨q.out.out⁻¹ * σ.1 ^ Function.minimalPeriod (σ.1 • ·) q.out *
      q.out.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem H σ.1 q.out⟩

noncomputable def transferNormNaturalityFrobeniusTransferTermPreimage
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    E.field.field.toSubgroup ⧸ D.extensionInertiaWithin E.field.field L hL :=
  (D.transferNormNaturalityFrobeniusIntermediateEquiv E L hL).symm
    (D.transferNormNaturalityFrobeniusTransferTerm E L hL σ q)

theorem transferNormNaturalityFrobeniusTransferTermPreimage_degree
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    ∃ n : ℕ, 0 < n ∧
      D.extensionNormalizedDegree E.field L hL
        (D.transferNormNaturalityFrobeniusTransferTermPreimage
          E L hL σ q) =
          (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
  let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL
  let : H.FiniteIndex :=
    D.transferNormNaturalityFrobeniusIntermediateFiniteIndex E L hL
  let := H.fintypeQuotientOfFiniteIndex
  let m := Function.minimalPeriod (σ.1 • ·) q.out
  let N := m * D.frobeniusExponent E.base L (hL.trans E.below) σ
  let u := D.transferNormNaturalityFrobeniusTransferTermPreimage
    E L hL σ q
  let f := (E.residueDegree : ℕ)
  let : Finite (orbit (Subgroup.zpowers σ.1) q.out) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hf : 0 < f := E.residueDegree.property
  have hm : 0 < m := by
    have hm0 : Function.minimalPeriod (σ.1 • ·) q.out ≠ 0 :=
      NeZero.ne _
    simpa [m] using Nat.pos_of_ne_zero hm0
  have hN : 0 < N := Nat.mul_pos hm
    (D.frobeniusExponent_pos E.base L (hL.trans E.below) σ)
  have hu :
      D.finiteReciprocityNaturalityFrobeniusTowerMap
          E.base.field E.field.field L L
          (hL.trans E.below) hL E.below le_rfl u =
        (D.transferNormNaturalityFrobeniusTransferTerm
          E L hL σ q).1 := by
    exact congrArg Subtype.val
      ((D.transferNormNaturalityFrobeniusIntermediateEquiv
        E L hL).apply_symm_apply
          (D.transferNormNaturalityFrobeniusTransferTerm
            E L hL σ q))
  have hconj :
      D.extensionNormalizedDegree E.base L (hL.trans E.below)
          (D.transferNormNaturalityFrobeniusTransferTerm
            E L hL σ q).1 =
        D.extensionNormalizedDegree E.base L (hL.trans E.below)
          (σ.1 ^ m) := by
    change D.extensionNormalizedDegree E.base L (hL.trans E.below)
        (q.out.out⁻¹ * σ.1 ^ m * q.out.out) = _
    rw [map_mul, map_mul, map_inv]
    simp [mul_comm]
  have hdegree : f •
      (D.extensionNormalizedDegree E.field L hL u).toAdd =
        N • (1 : ZHat) := by
    calc
      f • (D.extensionNormalizedDegree E.field L hL u).toAdd =
          (D.extensionNormalizedDegree E.base L (hL.trans E.below)
            (D.finiteReciprocityNaturalityFrobeniusTowerMap
              E.base.field E.field.field L L
              (hL.trans E.below) hL E.below le_rfl u)).toAdd := by
        symm
        exact D.finiteReciprocityNaturalityFrobeniusTowerMap_degree
          E L L (hL.trans E.below) hL le_rfl u
      _ = (D.extensionNormalizedDegree E.base L (hL.trans E.below)
          (σ.1 ^ m)).toAdd := by rw [hu, hconj]
      _ = N • (1 : ZHat) := by
        rw [map_pow,
          D.extensionNormalizedDegree_frobenius_eq_pow
            E.base L (hL.trans E.below) σ]
        change m •
            (D.frobeniusExponent E.base L (hL.trans E.below) σ •
              (1 : ZHat)) = N • (1 : ZHat)
        rw [smul_smul]
  obtain ⟨n, hn, hnEq⟩ :=
    transferNormNaturality_zHat_positive_nat_of_nsmul_eq_nat f N hf hN
      (D.extensionNormalizedDegree E.field L hL u).toAdd hdegree
  refine ⟨n, hn, ?_⟩
  apply Multiplicative.ext
  exact hnEq

noncomputable def transferNormNaturalityTransferFrobeniusLift
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    D.FrobeniusElements E.field L hL :=
  ⟨D.transferNormNaturalityFrobeniusTransferTermPreimage
      E L hL σ q,
    D.transferNormNaturalityFrobeniusTransferTermPreimage_degree
      E L hL σ q⟩

@[simp]
theorem transferNormNaturalityTransferFrobeniusLift_coe
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    (D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q).1 =
      D.transferNormNaturalityFrobeniusTransferTermPreimage
        E L hL σ q := rfl

theorem transferNormNaturalityTransferFrobeniusLift_towerMap
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    D.finiteReciprocityNaturalityFrobeniusTowerMap
        E.base.field E.field.field L L
        (hL.trans E.below) hL E.below le_rfl
        (D.transferNormNaturalityTransferFrobeniusLift
          E L hL σ q).1 =
      (D.transferNormNaturalityFrobeniusTransferTerm
        E L hL σ q).1 := by
  exact congrArg Subtype.val
    ((D.transferNormNaturalityFrobeniusIntermediateEquiv
      E L hL).apply_symm_apply
        (D.transferNormNaturalityFrobeniusTransferTerm
          E L hL σ q))

theorem transferNormNaturalityTransferFrobeniusLift_closure_map
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let f := D.finiteReciprocityNaturalityFrobeniusTowerMap
      E.base.field E.field.field L L
      (hL.trans E.below) hL E.below le_rfl
    (D.frobeniusClosure E.field L hL β).toSubgroup.map f =
      (closedSubgroupGenerated
        ({(D.transferNormNaturalityFrobeniusTransferTerm
          E L hL σ q).1} : Set
            (E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
              (hL.trans E.below))) : Subgroup
                (E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
                  (hL.trans E.below))) := by
  dsimp only
  let β := D.transferNormNaturalityTransferFrobeniusLift
    E L hL σ q
  let Γβ := D.frobeniusClosure E.field L hL β
  let f := D.finiteReciprocityNaturalityFrobeniusTowerMap
    E.base.field E.field.field L L
    (hL.trans E.below) hL E.below le_rfl
  let fc := D.finiteReciprocityNaturalityFrobeniusTowerMapContinuous
    E.base.field E.field.field L L
    (hL.trans E.below) hL E.below le_rfl
  let P := E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
    (hL.trans E.below)
  let u := (D.transferNormNaturalityFrobeniusTransferTerm
    E L hL σ q).1
  have hβu : f β.1 = u :=
    D.transferNormNaturalityTransferFrobeniusLift_towerMap
      E L hL σ q
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    change x ∈ Γβ.toSubgroup at hx
    have hx' : x ∈
        (closedSubgroupGenerated
          ({(D.transferNormNaturalityTransferFrobeniusLift
            E L hL σ q).1} : Set
        (E.field.field.toSubgroup ⧸
          D.extensionInertiaWithin E.field.field L hL))).toSubgroup := by
      simpa only [Γβ, DegreeData.frobeniusClosure, Set.range_unique] using hx
    have hmap := map_mem_closedSubgroupGenerated_singleton
      fc (D.transferNormNaturalityTransferFrobeniusLift E L hL σ q).1 hx'
    change f x ∈
      (closedSubgroupGenerated ({f β.1} : Set P) : Subgroup P) at hmap
    rw [hβu] at hmap
    exact hmap
  · have hK'compact : CompactSpace E.field.field.toSubgroup :=
      isCompact_iff_compactSpace.mp E.field.field.isClosed'.isCompact
    let : CompactSpace E.field.field.toSubgroup := hK'compact
    let : IsClosed
        (D.extensionInertiaWithin E.field.field L hL :
          Set E.field.field.toSubgroup) :=
      D.extensionInertiaWithin_isClosed E.field L hL
    let : IsClosed (D.extensionInertiaWithin E.base.field L
        (hL.trans E.below) : Set E.base.field.toSubgroup) :=
      D.extensionInertiaWithin_isClosed E.base L (hL.trans E.below)
    have hmapClosed : IsClosed
        ((Γβ.toSubgroup.map f : Subgroup P) : Set P) := by
      have hrange : ((Γβ.toSubgroup.map f : Subgroup P) : Set P) =
          Set.range (fun x : Γβ => f x.1) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x.1, x.2, rfl⟩
      rw [hrange]
      have hclosed :=
        ((isCompact_univ (X := Γβ)).image
          (fc.continuous.comp continuous_subtype_val)).isClosed
      change IsClosed
        ((fun x : Γβ => fc.toMonoidHom x.1) '' Set.univ) at hclosed
      have hclosed' :
          IsClosed (Set.range (fun x : Γβ => fc.toMonoidHom x.1)) := by
        simpa only [Set.image_univ] using hclosed
      have hfc : fc.toMonoidHom = f := by
        rfl
      rw [hfc] at hclosed'
      exact hclosed'
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      have hβmem : β.1 ∈ Γβ.toSubgroup := by
        have hgen : β.1 ∈
            (closedSubgroupGenerated ({β.1} : Set _) : Subgroup _) :=
          Subgroup.le_topologicalClosure _
            (Subgroup.subset_closure (by simp))
        simpa [Γβ, β, DegreeData.frobeniusClosure] using hgen
      exact ⟨β.1, hβmem, hβu⟩
    · exact hmapClosed

theorem transferNormNaturalityTransferFrobeniusLift_mem_fixedSubgroup_iff_stabilizer
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL)))
    (k' : E.field.field.toSubgroup) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let kM : extensionSubgroup E.base.field E.field.field E.below :=
      ⟨Subgroup.inclusion E.below k', k'.2⟩
    k' ∈ extensionSubgroup E.field.field
        (D.frobeniusFixedField E.field L hL β)
          (D.frobeniusFixedField_le E.field L hL β) ↔
      kM ∈ MulAction.stabilizer
        (extensionSubgroup E.base.field E.field.field E.below)
        (QuotientGroup.mk tK⁻¹ :
          E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S
            (D.frobeniusFixedField_le E.base L
              (hL.trans E.below) σ)) := by
  dsimp only
  let P := E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
    (hL.trans E.below)
  let P' := E.field.field.toSubgroup ⧸
    D.extensionInertiaWithin E.field.field L hL
  let f : P' →* P := D.finiteReciprocityNaturalityFrobeniusTowerMap
    E.base.field E.field.field L L
    (hL.trans E.below) hL E.below le_rfl
  let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup E L hL
  let : H.FiniteIndex :=
    D.transferNormNaturalityFrobeniusIntermediateFiniteIndex E L hL
  have hHclosed : IsClosed (H : Set P) :=
    D.transferNormNaturalityFrobeniusIntermediate_isClosed E L hL
  let β := D.transferNormNaturalityTransferFrobeniusLift
    E L hL σ q
  let Γβ := D.frobeniusClosure E.field L hL β
  let Γ := D.frobeniusClosure E.base L (hL.trans E.below) σ
  let m := Function.minimalPeriod (σ.1 • ·) q.out
  let t : P := q.out.out
  let tK : E.base.field.toSubgroup := Quotient.out t
  let u : P :=
    (D.transferNormNaturalityFrobeniusTransferTerm E L hL σ q).1
  let Cu : Subgroup P :=
    (closedSubgroupGenerated ({u} : Set P) : Subgroup P)
  let Cpow : Subgroup P :=
    (closedSubgroupGenerated ({σ.1 ^ m} : Set P) : Subgroup P)
  let c : P →ₜ* P :=
    { toMonoidHom := (MulAut.conj t).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj t }
  let ci : P →ₜ* P :=
    { toMonoidHom := (MulAut.conj t⁻¹).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj t⁻¹ }
  have hc_apply (y : P) : c y = t * y * t⁻¹ := rfl
  have hci_apply (y : P) : ci y = t⁻¹ * y * t := by
    change t⁻¹ * y * (t⁻¹)⁻¹ = t⁻¹ * y * t
    rw [inv_inv]
  have hclosureMap : Γβ.toSubgroup.map f = Cu := by
    simpa [Γβ, Cu, u, β, f] using
      D.transferNormNaturalityTransferFrobeniusLift_closure_map
        E L hL σ q
  have hpow : Cpow = Γ.toSubgroup ⊓ MulAction.stabilizer P q.out := by
    simpa [Cpow, Γ, DegreeData.frobeniusClosure, m] using
      closedSubgroupGenerated_pow_eq_inf_stabilizer
        H hHclosed σ.1 q.out
  have hcu : c u = σ.1 ^ m := by
    change t * (t⁻¹ * σ.1 ^ m * t) * t⁻¹ = σ.1 ^ m
    simp [mul_assoc]
  have hcig : ci (σ.1 ^ m) = u := by
    rw [hci_apply]
    rfl
  have hVeq : MulAction.stabilizer P q.out =
      H.map (MulAut.conj t).toMonoidHom := by
    have hx : q.out = t • (QuotientGroup.mk 1 : P ⧸ H) := by
      symm
      change QuotientGroup.mk (t * 1) = q.out
      rw [mul_one]
      exact Quotient.out_eq' q.out
    rw [hx, stabilizer_smul_eq_stabilizer_map_conj,
      MulAction.stabilizer_quotient]
  have hclosure_iff (x : P') :
      x ∈ Γβ.toSubgroup ↔ c (f x) ∈ Γ.toSubgroup := by
    constructor
    · intro hx
      have hfx : f x ∈ Cu := by
        rw [← hclosureMap]
        exact ⟨x, hx, rfl⟩
      have hcx := map_mem_closedSubgroupGenerated_singleton c u hfx
      rw [hcu] at hcx
      change c (f x) ∈ Cpow at hcx
      rw [hpow] at hcx
      exact hcx.1
    · intro hx
      have hfxH : f x ∈ H := ⟨x, rfl⟩
      have hcfxV : c (f x) ∈ MulAction.stabilizer P q.out := by
        rw [hVeq]
        exact ⟨f x, hfxH, rfl⟩
      have hcfx : c (f x) ∈ Cpow := by
        rw [hpow]
        exact ⟨hx, hcfxV⟩
      have hcix := map_mem_closedSubgroupGenerated_singleton
        ci (σ.1 ^ m) hcfx
      rw [hcig] at hcix
      have hif : ci (c (f x)) = f x := by
        rw [hci_apply, hc_apply]
        simp [mul_assoc]
      rw [hif] at hcix
      have hmap : f x ∈ Γβ.toSubgroup.map f := by
        rw [hclosureMap]
        exact hcix
      exact (Subgroup.mem_map_iff_mem
        (D.transferNormNaturalityFrobeniusTowerMap_injective
          E L hL)).mp hmap
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
  let kM : extensionSubgroup E.base.field E.field.field E.below :=
    ⟨Subgroup.inclusion E.below k', k'.2⟩
  rw [D.extensionSubgroup_frobeniusFixedField E.field L hL β]
  change QuotientGroup.mk k' ∈ Γβ.toSubgroup ↔ _
  rw [hclosure_iff]
  rw [mem_relativeNormDoubleCoset_stabilizer_iff
    E.base.field E.field.field S hSK E.below tK⁻¹ kM]
  let zK : E.base.field.toSubgroup :=
    tK * Subgroup.inclusion E.below k' * tK⁻¹
  have htz : c (f (QuotientGroup.mk k')) = QuotientGroup.mk zK := by
    change t * QuotientGroup.mk (Subgroup.inclusion E.below k') * t⁻¹ =
      QuotientGroup.mk zK
    have htK : (QuotientGroup.mk tK : P) = t := Quotient.out_eq' t
    rw [← htK]
    rfl
  rw [htz]
  rw [← D.mem_frobeniusFixedSubgroupWithin_iff E.base L
    (hL.trans E.below) σ zK]
  rw [← D.extensionSubgroup_frobeniusFixedField E.base L
    (hL.trans E.below) σ]
  rw [mem_extensionSubgroup_iff]
  change zK.1 ∈ S.toSubgroup ↔ _
  simp [zK, kM, tK, mul_assoc]

theorem transferNormNaturalityTransferFrobeniusLift_fixedSubgroup_map
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let e := transferNormNaturalityIntermediateAbsoluteEquiv
      E.base.field E.field.field E.below
    (extensionSubgroup E.field.field
      (D.frobeniusFixedField E.field L hL β)
        (D.frobeniusFixedField_le E.field L hL β)).map e.toMonoidHom =
      MulAction.stabilizer
        (extensionSubgroup E.base.field E.field.field E.below)
        (QuotientGroup.mk tK⁻¹ :
          E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S
            (D.frobeniusFixedField_le E.base L
              (hL.trans E.below) σ)) := by
  dsimp only
  let e := transferNormNaturalityIntermediateAbsoluteEquiv
    E.base.field E.field.field E.below
  ext kM
  obtain ⟨k', rfl⟩ := e.surjective kM
  change e k' ∈ Subgroup.map e.toMonoidHom _ ↔ _
  have hmem : e k' ∈ Subgroup.map e.toMonoidHom
      (extensionSubgroup E.field.field
        (D.frobeniusFixedField E.field L hL
          (D.transferNormNaturalityTransferFrobeniusLift
            E L hL σ q))
        (D.frobeniusFixedField_le E.field L hL
          (D.transferNormNaturalityTransferFrobeniusLift
            E L hL σ q))) ↔
      k' ∈ extensionSubgroup E.field.field
        (D.frobeniusFixedField E.field L hL
          (D.transferNormNaturalityTransferFrobeniusLift
            E L hL σ q))
        (D.frobeniusFixedField_le E.field L hL
          (D.transferNormNaturalityTransferFrobeniusLift
            E L hL σ q)) :=
    Subgroup.mem_map_iff_mem e.injective
  rw [hmem]
  exact D.transferNormNaturalityTransferFrobeniusLift_mem_fixedSubgroup_iff_stabilizer
    E L hL σ q k'

end DegreeData

namespace Internal

private noncomputable def chosenTransferNormNaturalityTransferNormFiberEquiv
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    E.field.field.toSubgroup ⧸ extensionSubgroup E.field.field
        (D.frobeniusFixedField E.field L hL β)
          (D.frobeniusFixedField_le E.field L hL β) ≃
      (extensionSubgroup E.base.field E.field.field E.below) ⧸
        MulAction.stabilizer
          (extensionSubgroup E.base.field E.field.field E.below)
          (QuotientGroup.mk tK⁻¹ :
            E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S
              (D.frobeniusFixedField_le E.base L
                (hL.trans E.below) σ)) := by
  dsimp only
  let e := transferNormNaturalityIntermediateAbsoluteEquiv
    E.base.field E.field.field E.below
  let Sβsubgroup := extensionSubgroup E.field.field
    (D.frobeniusFixedField E.field L hL
      (D.transferNormNaturalityTransferFrobeniusLift E L hL σ q))
    (D.frobeniusFixedField_le E.field L hL
      (D.transferNormNaturalityTransferFrobeniusLift E L hL σ q))
  have hEq := D.transferNormNaturalityTransferFrobeniusLift_fixedSubgroup_map
    E L hL σ q
  exact (leftCosetEquivOfMulEquiv e Sβsubgroup).trans
    (Subgroup.quotientEquivOfEq hEq)

@[simp]
private theorem chosenTransferNormNaturalityTransferNormFiberEquiv_mk
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL)))
    (k' : E.field.field.toSubgroup) :
    Internal.chosenTransferNormNaturalityTransferNormFiberEquiv
        D E L hL σ q (QuotientGroup.mk k') =
      QuotientGroup.mk
        (transferNormNaturalityIntermediateAbsoluteEquiv
          E.base.field E.field.field E.below k') := by
  unfold chosenTransferNormNaturalityTransferNormFiberEquiv
  rfl

end Internal

end transferFrobeniusFibers

section transferNormFibers

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace Internal

private theorem transferNormNaturalityTransferNormFiber_term
    (D : DegreeData G) (A : Rep ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL)))
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ)) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let C := conjugateClosedSubgroup S tK.1
    let Sβ := D.frobeniusFixedField E.field L hL β
    let hSβK' := D.frobeniusFixedField_le E.field L hL β
    ∀ (hSβC : Sβ.toSubgroup ≤ C.toSubgroup)
      (kq : E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field Sβ hSβK'),
      relativeCosetAction A E.base.field S hSK π
          ((Internal.chosenTransferNormNaturalityTransferNormFiberEquiv
            D E L hL σ q kq).out •
              (QuotientGroup.mk tK⁻¹ :
                E.base.field.toSubgroup ⧸
                  extensionSubgroup E.base.field S hSK)) =
        relativeCosetAction A E.field.field Sβ hSβK'
          (fixedFieldInclusion A C Sβ hSβC
            (conjugateFixedElement A S tK.1 π)) kq := by
  dsimp only
  let β := D.transferNormNaturalityTransferFrobeniusLift E L hL σ q
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
  let tK : E.base.field.toSubgroup := Quotient.out q.out.out
  let C := conjugateClosedSubgroup S tK.1
  let Sβ := D.frobeniusFixedField E.field L hL β
  let hSβK' := D.frobeniusFixedField_le E.field L hL β
  intro hSβC kq
  refine QuotientGroup.induction_on kq ?_
  intro k'
  let M := extensionSubgroup E.base.field E.field.field E.below
  let φ : E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK :=
    QuotientGroup.mk tK⁻¹
  let kM : M := transferNormNaturalityIntermediateAbsoluteEquiv
    E.base.field E.field.field E.below k'
  let fiberEquiv := Internal.chosenTransferNormNaturalityTransferNormFiberEquiv
    D E L hL σ q
  let r : M ⧸ stabilizer M φ := fiberEquiv (QuotientGroup.mk k')
  have hrmk : (QuotientGroup.mk r.out : M ⧸ stabilizer M φ) =
      QuotientGroup.mk kM := by
    calc
      QuotientGroup.mk r.out = r := Quotient.out_eq' r
      _ = fiberEquiv (QuotientGroup.mk k') := rfl
      _ = QuotientGroup.mk kM :=
        Internal.chosenTransferNormNaturalityTransferNormFiberEquiv_mk
          D E L hL σ q k'
  have hrel : r.out⁻¹ * kM ∈ stabilizer M φ :=
    QuotientGroup.eq.mp hrmk
  have hact : r.out • φ = kM • φ := by
    have hh := congrArg (fun z => r.out • z) hrel
    simpa [mul_smul] using hh.symm
  change relativeCosetAction A E.base.field S hSK π (r.out • φ) = _
  rw [hact]
  change relativeCosetAction A E.base.field S hSK π
      (QuotientGroup.mk (kM.1 * tK⁻¹)) = _
  rw [relativeCosetAction_mk, relativeCosetAction_mk]
  simp only [fixedFieldInclusion_coe, conjugateFixedElement_coe]
  change A.ρ (k'.1 * tK.1⁻¹) π.1 = A.ρ k'.1 (A.ρ tK.1⁻¹ π.1)
  rw [map_mul]
  rfl

private theorem transferNormNaturalityTransferNormFiber_sum
    (D : DegreeData G) (A : Rep ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : DegreeData.FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    [hL'finite : Finite
      (E.field.field.toSubgroup ⧸ extensionSubgroup E.field.field L hL)]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL)))
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ))
    (hSβC :
      let β := D.transferNormNaturalityTransferFrobeniusLift
        E L hL σ q
      let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
      let tK : E.base.field.toSubgroup := Quotient.out q.out.out
      (D.frobeniusFixedField E.field L hL β).toSubgroup ≤
        (conjugateClosedSubgroup S tK.1).toSubgroup) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let C := conjugateClosedSubgroup S tK.1
    let Sβ := D.frobeniusFixedField E.field L hL β
    let hSβK' := D.frobeniusFixedField_le E.field L hL β
    let M := extensionSubgroup E.base.field E.field.field E.below
    let φ : E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK :=
      QuotientGroup.mk tK⁻¹
    letI : Finite (E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field Sβ hSβK') :=
      D.frobeniusFixedField_finite E.field L hL β
    letI : Fintype (E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field Sβ hSβK') := Fintype.ofFinite _
    let fiberEquiv := Internal.chosenTransferNormNaturalityTransferNormFiberEquiv
      D E L hL σ q
    letI : Fintype (M ⧸ stabilizer M φ) :=
      Fintype.ofEquiv
        (E.field.field.toSubgroup ⧸
          extensionSubgroup E.field.field Sβ hSβK') fiberEquiv
    ∑ r : M ⧸ stabilizer M φ,
        relativeCosetAction A E.base.field S hSK π (r.out • φ) =
      ((relativeNorm A E.field.field Sβ hSβK'
        (fixedFieldInclusion A C Sβ hSβC
          (conjugateFixedElement A S tK.1 π)) :
            ambientFixedAddSubgroup A E.field.field) : A.V) := by
  dsimp only
  let β := D.transferNormNaturalityTransferFrobeniusLift E L hL σ q
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
  let tK : E.base.field.toSubgroup := Quotient.out q.out.out
  let C := conjugateClosedSubgroup S tK.1
  let Sβ := D.frobeniusFixedField E.field L hL β
  let hSβK' := D.frobeniusFixedField_le E.field L hL β
  let M := extensionSubgroup E.base.field E.field.field E.below
  let φ : E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK :=
    QuotientGroup.mk tK⁻¹
  let : Finite (E.field.field.toSubgroup ⧸
      extensionSubgroup E.field.field Sβ hSβK') :=
    D.frobeniusFixedField_finite E.field L hL β
  let : Fintype (E.field.field.toSubgroup ⧸
      extensionSubgroup E.field.field Sβ hSβK') := Fintype.ofFinite _
  let fiberEquiv := Internal.chosenTransferNormNaturalityTransferNormFiberEquiv
    D E L hL σ q
  let : Fintype (M ⧸ stabilizer M φ) :=
    Fintype.ofEquiv
      (E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field Sβ hSβK') fiberEquiv
  rw [relativeNorm_apply_coe, relativeNormValue]
  calc
    (∑ r : M ⧸ stabilizer M φ,
        relativeCosetAction A E.base.field S hSK π (r.out • φ)) =
      ∑ kq : E.field.field.toSubgroup ⧸
          extensionSubgroup E.field.field Sβ hSβK',
        relativeCosetAction A E.base.field S hSK π
          ((fiberEquiv kq).out • φ) :=
      (fiberEquiv.sum_comp
        (fun r => relativeCosetAction A E.base.field S hSK π
          (r.out • φ))).symm
    _ = ∑ kq : E.field.field.toSubgroup ⧸
          extensionSubgroup E.field.field Sβ hSβK',
        relativeCosetAction A E.field.field Sβ hSβK'
          (fixedFieldInclusion A C Sβ hSβC
            (conjugateFixedElement A S tK.1 π)) kq := by
      apply Fintype.sum_congr
      intro kq
      exact Internal.transferNormNaturalityTransferNormFiber_term
        D A E L hL σ q π hSβC kq

end Internal

end transferNormFibers

section transferredFixedFields

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

theorem transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let C := conjugateClosedSubgroup S tK.1
    let Sβ := D.frobeniusFixedField E.field L hL β
    Sβ.toSubgroup ≤ C.toSubgroup := by
  dsimp only
  intro x hx
  apply (conjugateClosedSubgroup_mem
    (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
    (Quotient.out q.out.out).1 x).2
  let k' : E.field.field.toSubgroup :=
    ⟨x, (D.frobeniusFixedField_le E.field L hL
      (D.transferNormNaturalityTransferFrobeniusLift E L hL σ q)) hx⟩
  have hxext : k' ∈ extensionSubgroup E.field.field
      (D.frobeniusFixedField E.field L hL
        (D.transferNormNaturalityTransferFrobeniusLift E L hL σ q))
      (D.frobeniusFixedField_le E.field L hL
        (D.transferNormNaturalityTransferFrobeniusLift E L hL σ q)) := by
    rw [mem_extensionSubgroup_iff]
    exact hx
  have hstab :=
    (D.transferNormNaturalityTransferFrobeniusLift_mem_fixedSubgroup_iff_stabilizer
      E L hL σ q k').1 hxext
  have hmem :=
    (mem_relativeNormDoubleCoset_stabilizer_iff
      E.base.field E.field.field
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ)
      (D.frobeniusFixedField_le E.base L (hL.trans E.below) σ)
      E.below (Quotient.out q.out.out)⁻¹
      (⟨Subgroup.inclusion E.below k', k'.2⟩ :
        extensionSubgroup E.base.field E.field.field E.below)).1 hstab
  change
    ((Quotient.out q.out.out)⁻¹).1⁻¹ *
        (Subgroup.inclusion E.below k').1 *
        ((Quotient.out q.out.out)⁻¹).1 ∈
      (D.frobeniusFixedField E.base L (hL.trans E.below) σ).toSubgroup at hmem
  have heq :
      ((Quotient.out q.out.out)⁻¹).1⁻¹ *
          (Subgroup.inclusion E.below k').1 *
          ((Quotient.out q.out.out)⁻¹).1 =
        (Quotient.out q.out.out).1 * x *
          (Quotient.out q.out.out).1⁻¹ := by
    simp [k']
  rw [heq] at hmem
  exact hmem

theorem transferNormNaturalityTransferFrobenius_fixedField_isUnramified_conjugate
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : D.FrobeniusElements E.base L (hL.trans E.below))
    (q : Quotient (orbitRel (Subgroup.zpowers σ.1)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            E L hL))) :
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let C := conjugateClosedSubgroup S tK.1
    let Sβ := D.frobeniusFixedField E.field L hL β
    let hSβC := D.transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
      E L hL σ q
    (DegreeData.AbstractExtension.mk Sβ C hSβC).IsUnramified D := by
  dsimp only
  let β := D.transferNormNaturalityTransferFrobeniusLift E L hL σ q
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let tK : E.base.field.toSubgroup := Quotient.out q.out.out
  let C := conjugateClosedSubgroup S tK.1
  let Sβ := D.frobeniusFixedField E.field L hL β
  have hSβC : Sβ.toSubgroup ≤ C.toSubgroup := by
    exact D.transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
      E L hL σ q
  rw [(DegreeData.AbstractExtension.mk Sβ C hSβC).isUnramified_iff_inertia_le D]
  intro x hx
  have hxC : x ∈ C.toSubgroup := hx.1
  have hxd : D.degree x = 1 := hx.2
  have hconjS : tK.1 * x * tK.1⁻¹ ∈ S.toSubgroup := by
    exact (conjugateClosedSubgroup_mem S tK.1 x).1 hxC
  have hconjd : D.degree (tK.1 * x * tK.1⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hxd]
    simp
  have hconjI : tK.1 * x * tK.1⁻¹ ∈
      (D.fieldInertia S).toSubgroup := by
    exact ⟨hconjS, hconjd⟩
  have hconjIL : tK.1 * x * tK.1⁻¹ ∈
      (D.fieldInertia L).toSubgroup := by
    rw [← D.frobeniusFixedField_fieldInertia
      E.base L (hL.trans E.below) σ]
    exact hconjI
  have hxK : x ∈ E.base.field.toSubgroup := by
    have hconjK : tK.1 * x * tK.1⁻¹ ∈ E.base.field.toSubgroup :=
      (D.frobeniusFixedField_le E.base L (hL.trans E.below) σ) hconjS
    have hback := E.base.field.toSubgroup.mul_mem
      (E.base.field.toSubgroup.mul_mem
        (E.base.field.toSubgroup.inv_mem tK.2) hconjK) tK.2
    simpa [mul_assoc] using hback
  let xK : E.base.field.toSubgroup := ⟨x, hxK⟩
  let yK : E.base.field.toSubgroup :=
    ⟨tK.1 * x * tK.1⁻¹,
      E.base.field.toSubgroup.mul_mem
        (E.base.field.toSubgroup.mul_mem tK.2 hxK)
        (E.base.field.toSubgroup.inv_mem tK.2)⟩
  have hyL : yK ∈
      extensionSubgroup E.base.field L (hL.trans E.below) := by
    rw [mem_extensionSubgroup_iff]
    exact hconjIL.1
  have hxLext : xK ∈
      extensionSubgroup E.base.field L (hL.trans E.below) := by
    have hback := hLnormal.conj_mem yK hyL tK⁻¹
    simpa [xK, yK, tK, mul_assoc] using hback
  have hxL : x ∈ L.toSubgroup := by
    exact (mem_extensionSubgroup_iff E.base.field L
      (hL.trans E.below) xK).1 hxLext
  have hxIL : x ∈ (D.fieldInertia L).toSubgroup := ⟨hxL, hxd⟩
  have hxISβ : x ∈ (D.fieldInertia Sβ).toSubgroup := by
    rw [D.frobeniusFixedField_fieldInertia E.field L hL β]
    exact hxIL
  exact hxISβ.1

end DegreeData

end transferredFixedFields

section transferNormArithmetic

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

theorem transferNormNaturalityTransferFrobenius_conjugatePrime_isPrime
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (F : FiniteAbstractFieldExtension G) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ F.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup F.base.field L (hL.trans F.below)).Normal]
    [hL'normal : (extensionSubgroup F.field.field L hL).Normal]
    [hLfinite : Finite
      (F.field.field.toSubgroup ⧸ extensionSubgroup F.field.field L hL)]
    (σ : D.FrobeniusElements
      (F.toFiniteResidueAbstractExtension D).base L
      (hL.trans F.below) (hLnormal := by
        change (extensionSubgroup F.base.field L
          (hL.trans F.below)).Normal
        exact hLnormal))
    (q :
      letI : (extensionSubgroup
          (F.toFiniteResidueAbstractExtension D).base.field L
            (hL.trans F.below)).Normal := by
        change (extensionSubgroup F.base.field L
          (hL.trans F.below)).Normal
        exact hLnormal
      letI : (extensionSubgroup
          (F.toFiniteResidueAbstractExtension D).field.field L hL).Normal := by
        change (extensionSubgroup F.field.field L hL).Normal
        exact hL'normal
      Quotient (orbitRel (Subgroup.zpowers σ.1)
      (((F.toFiniteResidueAbstractExtension D).base.field.toSubgroup ⧸
        D.extensionInertiaWithin
          (F.toFiniteResidueAbstractExtension D).base.field L
            (hL.trans F.below)) ⧸
          D.transferNormNaturalityFrobeniusIntermediateSubgroup
            (F.toFiniteResidueAbstractExtension D) L hL
            (hLnormal := by
              change (extensionSubgroup F.base.field L
                (hL.trans F.below)).Normal
              exact hLnormal)
            (hL'normal := by
              change (extensionSubgroup F.field.field L hL).Normal
              exact hL'normal))))
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField
        (F.toFiniteResidueAbstractExtension D).base L
        (hL.trans F.below) (hLnormal := by
          change (extensionSubgroup F.base.field L
            (hL.trans F.below)).Normal
          exact hLnormal) σ))
    (hπ :
      let KR := (F.toFiniteResidueAbstractExtension D).base
      letI :
          (extensionSubgroup KR.field L (hL.trans F.below)).Normal := by
        change (extensionSubgroup F.base.field L
          (hL.trans F.below)).Normal
        exact hLnormal
      let T : FiniteTower G := {
        top := L
        middle := F.field.field
        base := F.base.field
        top_le_middle := hL
        middle_le_base := F.below
        finiteTopQuotient := hLfinite
        finiteBaseQuotient := F.finiteQuotient }
      letI : Finite (F.base.field.toSubgroup ⧸
          extensionSubgroup F.base.field L (hL.trans F.below)) :=
        T.totalQuotientFinite
      let S := D.frobeniusFixedField
        KR L (hL.trans F.below) σ
      let Sfinite : FiniteAbstractField G := {
        field := S
        finite := D.frobeniusFixedField_absoluteFinite
          F.base L (hL.trans F.below) σ }
      v.IsPrimeElement Sfinite π) :
    let E := F.toFiniteResidueAbstractExtension D
    letI hLnormalE :
        (extensionSubgroup E.base.field L (hL.trans E.below)).Normal := by
      change (extensionSubgroup F.base.field L
        (hL.trans F.below)).Normal
      exact hLnormal
    letI hL'normalE : (extensionSubgroup E.field.field L hL).Normal := by
      change (extensionSubgroup F.field.field L hL).Normal
      exact hL'normal
    let T : FiniteTower G := {
      top := L
      middle := F.field.field
      base := F.base.field
      top_le_middle := hL
      middle_le_base := F.below
      finiteTopQuotient := hLfinite
      finiteBaseQuotient := F.finiteQuotient }
    letI : Finite (F.base.field.toSubgroup ⧸
        extensionSubgroup F.base.field L (hL.trans F.below)) :=
      T.totalQuotientFinite
    let β := D.transferNormNaturalityTransferFrobeniusLift
      E L hL σ q
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let Sfinite : FiniteAbstractField G := {
      field := S
      finite := by
        simpa [E, S,
          FiniteAbstractFieldExtension.toFiniteResidueAbstractExtension,
          FiniteAbstractField.toFiniteResidueAbstractField] using
          D.frobeniusFixedField_absoluteFinite
          F.base L (hL.trans F.below) σ }
    let tK : E.base.field.toSubgroup := Quotient.out q.out.out
    let Cfinite := Sfinite.conjugate tK.1
    let Sβ := D.frobeniusFixedField E.field L hL β
    let Sβfinite : FiniteAbstractField G := {
      field := Sβ
      finite := by
        simpa [E, Sβ,
          FiniteAbstractFieldExtension.toFiniteResidueAbstractExtension,
          FiniteAbstractField.toFiniteResidueAbstractField] using
          D.frobeniusFixedField_absoluteFinite F.field L hL β }
    let hSβC : Sβfinite.field.toSubgroup ≤ Cfinite.field.toSubgroup := by
      change Sβ.toSubgroup ≤
        (conjugateClosedSubgroup S tK.1).toSubgroup
      exact D.transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
        E L hL σ q
    v.IsPrimeElement Sβfinite
      (fixedFieldInclusion A Cfinite.field Sβfinite.field hSβC
        (conjugateFixedElement A S tK.1 π)) := by
  dsimp only
  let E := F.toFiniteResidueAbstractExtension D
  let hLnormalE :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal := by
    change (extensionSubgroup F.base.field L
      (hL.trans F.below)).Normal
    exact hLnormal
  let hL'normalE : (extensionSubgroup E.field.field L hL).Normal := by
    change (extensionSubgroup F.field.field L hL).Normal
    exact hL'normal
  let T : FiniteTower G := {
    top := L
    middle := F.field.field
    base := F.base.field
    top_le_middle := hL
    middle_le_base := F.below
    finiteTopQuotient := hLfinite
    finiteBaseQuotient := F.finiteQuotient }
  let hLbaseFinite : Finite (F.base.field.toSubgroup ⧸
      extensionSubgroup F.base.field L (hL.trans F.below)) :=
    T.totalQuotientFinite
  let β := D.transferNormNaturalityTransferFrobeniusLift
    E L hL σ q
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let Sfinite : FiniteAbstractField G := {
    field := S
    finite := by
      simpa [E, S,
        FiniteAbstractFieldExtension.toFiniteResidueAbstractExtension,
        FiniteAbstractField.toFiniteResidueAbstractField] using
        D.frobeniusFixedField_absoluteFinite
        F.base L (hL.trans F.below) σ }
  let tK : E.base.field.toSubgroup := Quotient.out q.out.out
  let Cfinite := Sfinite.conjugate tK.1
  let Sβ := D.frobeniusFixedField E.field L hL β
  let Sβfinite : FiniteAbstractField G := {
    field := Sβ
    finite := by
      simpa [E, Sβ,
        FiniteAbstractFieldExtension.toFiniteResidueAbstractExtension,
        FiniteAbstractField.toFiniteResidueAbstractField] using
        D.frobeniusFixedField_absoluteFinite F.field L hL β }
  let hSβC : Sβfinite.field.toSubgroup ≤ Cfinite.field.toSubgroup := by
    change Sβ.toSubgroup ≤
      (conjugateClosedSubgroup S tK.1).toSubgroup
    exact D.transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
      E L hL σ q
  let hSβabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) Sβfinite.field
        (le_baseField Sβfinite.field)) :=
    Sβfinite.finite
  let hSβCfinite : Finite
      (Cfinite.field.toSubgroup ⧸
        extensionSubgroup Cfinite.field Sβfinite.field hSβC) :=
    FiniteIntermediateField.finite_extension_of_le
      (le_baseField Sβfinite.field) (le_baseField Cfinite.field) hSβC
  let EβC : FiniteAbstractFieldExtension G := {
    field := Sβfinite
    base := Cfinite
    below := hSβC
    finiteQuotient := hSβCfinite }
  let πC : ambientFixedAddSubgroup A Cfinite.field :=
    conjugateFixedElement A S tK.1 π
  have hπC : v.IsPrimeElement Cfinite πC := by
    rw [ValuationData.IsPrimeElement]
    rw [show v.valuationAt Cfinite πC = v.valuationAt Sfinite π by
      simpa [Cfinite, Sfinite, πC] using
        v.normalizedValuation_conjugate Sfinite tK.1 π]
    exact hπ
  have hUn : EβC.IsUnramified D := by
    exact D.transferNormNaturalityTransferFrobenius_fixedField_isUnramified_conjugate
      E L hL σ q
  exact v.prime_of_unramified EβC hUn πC hπC

theorem transferNormNaturalityNorm_eq_sum_transferNorms
    (D : DegreeData G) (A : Rep ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (F : FiniteAbstractFieldExtension G) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ F.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup F.base.field L (hL.trans F.below)).Normal]
    [hLfinite : Finite
      (F.field.field.toSubgroup ⧸ extensionSubgroup F.field.field L hL)]
    (σ : D.FrobeniusElements
      (F.toFiniteResidueAbstractExtension D).base L
      (hL.trans F.below) (hLnormal := by
        change (extensionSubgroup F.base.field L
          (hL.trans F.below)).Normal
        exact hLnormal))
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField
        (F.toFiniteResidueAbstractExtension D).base L
        (hL.trans F.below) (hLnormal := by
          change (extensionSubgroup F.base.field L
            (hL.trans F.below)).Normal
          exact hLnormal) σ)) :
    let E := F.toFiniteResidueAbstractExtension D
    letI hLnormalE :
        (extensionSubgroup E.base.field L (hL.trans E.below)).Normal := by
      change (extensionSubgroup F.base.field L
        (hL.trans F.below)).Normal
      exact hLnormal
    let T : FiniteTower G := {
      top := L
      middle := F.field.field
      base := F.base.field
      top_le_middle := hL
      middle_le_base := F.below
      finiteTopQuotient := hLfinite
      finiteBaseQuotient := F.finiteQuotient }
    letI : Finite (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field L (hL.trans E.below)) := by
      change Finite (F.base.field.toSubgroup ⧸
        extensionSubgroup F.base.field L (hL.trans F.below))
      exact T.totalQuotientFinite
    letI : Finite (E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field L hL) := by
      change Finite (F.field.field.toSubgroup ⧸
        extensionSubgroup F.field.field L hL)
      exact hLfinite
    letI : (extensionSubgroup E.field.field L hL).Normal :=
      transferNormNaturality_intermediateExtension_normal
        E.base.field E.field.field L hL E.below
    let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
    let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
    let M := extensionSubgroup E.base.field E.field.field E.below
    let ΩN := Quotient (orbitRel M
      (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK))
    letI : Finite (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field S hSK) :=
      D.frobeniusFixedField_finite E.base L (hL.trans E.below) σ
    letI : Fintype ΩN := Fintype.ofFinite _
    ((fixedFieldInclusion A E.base.field E.field.field E.below
      (relativeNorm A E.base.field S hSK π) :
        ambientFixedAddSubgroup A E.field.field) : A.V) =
      ∑ qN : ΩN,
        let qT := (D.transferNormNaturalityTransferNormOrbitEquiv
          E L hL σ).symm qN
        let β := D.transferNormNaturalityTransferFrobeniusLift
          E L hL σ qT
        let tK : E.base.field.toSubgroup := Quotient.out qT.out.out
        let C := conjugateClosedSubgroup S tK.1
        let Sβ := D.frobeniusFixedField E.field L hL β
        let hSβK' := D.frobeniusFixedField_le E.field L hL β
        let hSβC : Sβ.toSubgroup ≤ C.toSubgroup :=
          D.transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
            E L hL σ qT
        letI : Finite (E.field.field.toSubgroup ⧸
            extensionSubgroup E.field.field Sβ hSβK') :=
          D.frobeniusFixedField_finite E.field L hL β
        ((relativeNorm A E.field.field Sβ hSβK'
          (fixedFieldInclusion A C Sβ hSβC
            (conjugateFixedElement A S tK.1 π)) :
              ambientFixedAddSubgroup A E.field.field) : A.V) := by
  dsimp only
  let E := F.toFiniteResidueAbstractExtension D
  let hLnormalE :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal := by
    change (extensionSubgroup F.base.field L
      (hL.trans F.below)).Normal
    exact hLnormal
  let T : FiniteTower G := {
    top := L
    middle := F.field.field
    base := F.base.field
    top_le_middle := hL
    middle_le_base := F.below
    finiteTopQuotient := hLfinite
    finiteBaseQuotient := F.finiteQuotient }
  let hLbaseFinite : Finite (E.base.field.toSubgroup ⧸
      extensionSubgroup E.base.field L (hL.trans E.below)) := by
    change Finite (F.base.field.toSubgroup ⧸
      extensionSubgroup F.base.field L (hL.trans F.below))
    exact T.totalQuotientFinite
  let hLfieldFinite : Finite (E.field.field.toSubgroup ⧸
      extensionSubgroup E.field.field L hL) := by
    change Finite (F.field.field.toSubgroup ⧸
      extensionSubgroup F.field.field L hL)
    exact hLfinite
  let hL'normal : (extensionSubgroup E.field.field L hL).Normal :=
    transferNormNaturality_intermediateExtension_normal
      E.base.field E.field.field L hL E.below
  let S := D.frobeniusFixedField E.base L (hL.trans E.below) σ
  let hSK := D.frobeniusFixedField_le E.base L (hL.trans E.below) σ
  let M := extensionSubgroup E.base.field E.field.field E.below
  let ΩN := Quotient (orbitRel M
    (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK))
  let φ : ΩN →
      E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK :=
    Internal.chosenTransferNormNaturalityNormOrbitRepresentative
      D E L hL σ
  let : Finite (E.base.field.toSubgroup ⧸
      extensionSubgroup E.base.field S hSK) :=
    D.frobeniusFixedField_finite E.base L (hL.trans E.below) σ
  let : Fintype ΩN := Fintype.ofFinite _
  let (qN : ΩN) : Fintype (M ⧸ stabilizer M (φ qN)) := by
    letI : Finite (orbit M (φ qN)) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    letI := Fintype.ofFinite (orbit M (φ qN))
    exact Fintype.ofEquiv (orbit M (φ qN))
      (orbitEquivQuotientStabilizer M (φ qN))
  change ((relativeNorm A E.base.field S hSK π :
    ambientFixedAddSubgroup A E.base.field) : A.V) = _
  rw [relativeNorm_eq_sum_chosenOrbit_of_fintype A E.base.field S hSK M
    (Internal.chosenTransferNormNaturalityNormOrbitRepresentative_spec
      D E L hL σ) π]
  apply Fintype.sum_congr
  intro qN
  let qT := (D.transferNormNaturalityTransferNormOrbitEquiv
    E L hL σ).symm qN
  let β := D.transferNormNaturalityTransferFrobeniusLift
    E L hL σ qT
  let tK : E.base.field.toSubgroup := Quotient.out qT.out.out
  let C := conjugateClosedSubgroup S tK.1
  let Sβ := D.frobeniusFixedField E.field L hL β
  let hSβK' := D.frobeniusFixedField_le E.field L hL β
  let hSβC : Sβ.toSubgroup ≤ C.toSubgroup :=
    D.transferNormNaturalityTransferFrobenius_fixedField_le_conjugate
      E L hL σ qT
  let fiberEquiv :
      (E.field.field.toSubgroup ⧸ extensionSubgroup E.field.field Sβ hSβK') ≃
        (M ⧸ stabilizer M (φ qN)) :=
    Internal.chosenTransferNormNaturalityTransferNormFiberEquiv D E L hL σ qT
  let : Finite (E.field.field.toSubgroup ⧸
      extensionSubgroup E.field.field Sβ hSβK') :=
    D.frobeniusFixedField_finite E.field L hL β
  let : Fintype (E.field.field.toSubgroup ⧸
      extensionSubgroup E.field.field Sβ hSβK') :=
    Fintype.ofFinite _
  rw [relativeNorm_apply_coe, relativeNormValue]
  calc
    (∑ r : M ⧸ stabilizer M (φ qN),
        relativeCosetAction A E.base.field S hSK π
          ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer'
            M (E.base.field.toSubgroup ⧸ extensionSubgroup E.base.field S hSK)
              (Internal.chosenTransferNormNaturalityNormOrbitRepresentative_spec
                D E L hL σ)).symm ⟨qN, r⟩)) =
      ∑ r : M ⧸ stabilizer M (φ qN),
        relativeCosetAction A E.base.field S hSK π (r.out • φ qN) := by
      apply Fintype.sum_congr
      intro r
      rw [chosenOrbitClassEquiv_symm_apply]
    _ = ∑ kq : E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field Sβ hSβK',
        relativeCosetAction A E.base.field S hSK π
          ((fiberEquiv kq).out • φ qN) :=
      (fiberEquiv.sum_comp
        (fun r => relativeCosetAction A E.base.field S hSK π
          (r.out • φ qN))).symm
    _ = ∑ kq : E.field.field.toSubgroup ⧸
        extensionSubgroup E.field.field Sβ hSβK',
        relativeCosetAction A E.field.field Sβ hSβK'
          (fixedFieldInclusion A C Sβ hSβC
            (conjugateFixedElement A S tK.1 π)) kq := by
      apply Fintype.sum_congr
      intro kq
      exact Internal.transferNormNaturalityTransferNormFiber_term
        D A E L hL σ qT π hSβC kq

end DegreeData

end transferNormArithmetic

section frobeniusTransfer

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

noncomputable def transferNormNaturalityFrobeniusTransfer
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal] :
    Group.Abelianization (E.base.field.toSubgroup ⧸
        D.extensionInertiaWithin E.base.field L (hL.trans E.below)) →*
      Group.Abelianization (E.field.field.toSubgroup ⧸
        D.extensionInertiaWithin E.field.field L hL) := by
  let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup
    E L hL
  letI : H.FiniteIndex :=
    D.transferNormNaturalityFrobeniusIntermediateFiniteIndex E L hL
  let e := D.transferNormNaturalityFrobeniusIntermediateEquiv
    E L hL
  exact e.symm.abelianizationCongr.toMonoidHom.comp
    (Group.Abelianization.lift
      (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H)))

theorem transferNormNaturalityFrobeniusTransfer_doubleCoset_formula
    (D : DegreeData G) [IsTopologicalGroup G]
    (E : FiniteResidueAbstractExtension D) (L : ClosedSubgroup G)
    (hL : L.toSubgroup ≤ E.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup E.base.field L (hL.trans E.below)).Normal]
    [hL'normal : (extensionSubgroup E.field.field L hL).Normal]
    (σ : E.base.field.toSubgroup ⧸
      D.extensionInertiaWithin E.base.field L (hL.trans E.below)) :
    let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup
      E L hL
    letI : H.FiniteIndex :=
      D.transferNormNaturalityFrobeniusIntermediateFiniteIndex E L hL
    letI : Fintype (Quotient (orbitRel (Subgroup.zpowers σ)
        ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
          (hL.trans E.below)) ⧸ H))) :=
      Fintype.ofFinite _
    D.transferNormNaturalityFrobeniusTransfer E L hL
        (Group.Abelianization.of σ) =
      ∏ q : Quotient (orbitRel (Subgroup.zpowers σ)
          ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
            (hL.trans E.below)) ⧸ H)),
        Group.Abelianization.of
          ((D.transferNormNaturalityFrobeniusIntermediateEquiv
            E L hL).symm
              ⟨q.out.out⁻¹ * σ ^ Function.minimalPeriod (σ • ·) q.out *
                  q.out.out,
                QuotientGroup.out_conj_pow_minimalPeriod_mem
                  H σ q.out⟩) := by
  dsimp only
  let H := D.transferNormNaturalityFrobeniusIntermediateSubgroup
    E L hL
  let : H.FiniteIndex :=
    D.transferNormNaturalityFrobeniusIntermediateFiniteIndex E L hL
  let := Fintype.ofFinite
    (Quotient (orbitRel (Subgroup.zpowers σ)
      ((E.base.field.toSubgroup ⧸ D.extensionInertiaWithin E.base.field L
        (hL.trans E.below)) ⧸ H)))
  unfold transferNormNaturalityFrobeniusTransfer
  simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of]
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro q _
  exact abelianizationCongr_of
    (D.transferNormNaturalityFrobeniusIntermediateEquiv
      E L hL).symm _

end DegreeData
end frobeniusTransfer
end

end ClassFormation
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.Tensor
section
open scoped TensorProduct

noncomputable section

namespace LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [IsGalois K L]

abbrev LocalTensorAlgebra (vK : AbsoluteValue K ℝ) :=
  vK.Completion ⊗[K] L

noncomputable def localTensorConjugation
    (vK : AbsoluteValue K ℝ) (σ : L ≃ₐ[K] L) :
    LocalTensorAlgebra (L := L) vK ≃ₐ[vK.Completion]
      LocalTensorAlgebra (L := L) vK := by
  let f :
      LocalTensorAlgebra (L := L) vK →ₐ[vK.Completion]
        LocalTensorAlgebra (L := L) vK :=
    Algebra.TensorProduct.map
      (AlgHom.id vK.Completion vK.Completion) σ.toAlgHom
  let g :
      LocalTensorAlgebra (L := L) vK →ₐ[vK.Completion]
        LocalTensorAlgebra (L := L) vK :=
    Algebra.TensorProduct.map
      (AlgHom.id vK.Completion vK.Completion) σ.symm.toAlgHom
  exact AlgEquiv.ofAlgHom f g
    (by ext x; simp [f, g])
    (by ext x; simp [f, g])

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem localTensorConjugation_tmul
    (vK : AbsoluteValue K ℝ) (σ : L ≃ₐ[K] L)
    (b : vK.Completion) (x : L) :
    localTensorConjugation vK σ (b ⊗ₜ[K] x) =
      b ⊗ₜ[K] σ x :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem localTensorConjugation_one
    (vK : AbsoluteValue K ℝ)
    (z : LocalTensorAlgebra (L := L) vK) :
    localTensorConjugation vK (1 : L ≃ₐ[K] L) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp
  | add x y hx hy => simp [hx, hy]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem localTensorConjugation_mul
    (vK : AbsoluteValue K ℝ) (σ τ : L ≃ₐ[K] L)
    (z : LocalTensorAlgebra (L := L) vK) :
    localTensorConjugation vK (σ * τ) z =
      localTensorConjugation vK σ
        (localTensorConjugation vK τ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp
  | add x y hx hy => simp [hx, hy]

noncomputable abbrev localTensorUnitsAction
    (vK : AbsoluteValue K ℝ) :
    MulDistribMulAction
      (L ≃ₐ[K] L) (LocalTensorAlgebra (L := L) vK)ˣ where
  smul σ z :=
    Units.mapEquiv (localTensorConjugation vK σ).toMulEquiv z
  one_smul z := by
    apply Units.ext
    exact localTensorConjugation_one vK
      (z : LocalTensorAlgebra (L := L) vK)
  mul_smul σ τ z := by
    apply Units.ext
    exact localTensorConjugation_mul vK σ τ
      (z : LocalTensorAlgebra (L := L) vK)
  smul_mul σ x y := by
    apply Units.ext
    exact (localTensorConjugation vK σ).map_mul
      (x : LocalTensorAlgebra (L := L) vK)
      (y : LocalTensorAlgebra (L := L) vK)
  smul_one σ := by
    apply Units.ext
    exact (localTensorConjugation vK σ).map_one

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem localTensorUnitsAction_smul_coe
    (vK : AbsoluteValue K ℝ) (σ : L ≃ₐ[K] L)
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    letI := localTensorUnitsAction (K := K) (L := L) vK
    ((σ • z : (LocalTensorAlgebra (L := L) vK)ˣ) :
        LocalTensorAlgebra (L := L) vK) =
      localTensorConjugation vK σ
        (z : LocalTensorAlgebra (L := L) vK) :=
  rfl

noncomputable def conjugateWithAbsRingEquiv
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    WithAbs (absoluteValueConjugate w σ) ≃+* WithAbs w :=
  WithAbs.congr
    (absoluteValueConjugate w σ) w σ.toRingEquiv

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateWithAbsRingEquiv_isometry
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    Isometry (conjugateWithAbsRingEquiv w σ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateWithAbsRingEquiv_symm_isometry
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    Isometry (conjugateWithAbsRingEquiv w σ).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  change w (σ (σ⁻¹ x.ofAbs)) = w x.ofAbs
  exact congrArg w (σ.apply_symm_apply x.ofAbs)

noncomputable def conjugateCompletionRingEquiv
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    (absoluteValueConjugate w σ).Completion ≃+*
      w.Completion :=
  ((AbsoluteValue.Completion.equiv _).trans (UniformSpace.Completion.mapRingEquiv
      (conjugateWithAbsRingEquiv w σ)
    (conjugateWithAbsRingEquiv_isometry w σ).continuous
    (conjugateWithAbsRingEquiv_symm_isometry w σ).continuous)).trans (AbsoluteValue.Completion.equiv w).symm

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem conjugateCompletionRingEquiv_toCompletion
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) (x : L) :
    conjugateCompletionRingEquiv w σ
        (AbsoluteValue.toCompletion
          (absoluteValueConjugate w σ) x) =
      AbsoluteValue.toCompletion w (σ x) := by
  simp only [conjugateCompletionRingEquiv, RingEquiv.trans_apply,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.equiv_apply,
    AbsoluteValue.toCompletion_apply, AbsoluteValue.Completion.toCompletion_coe,
    UniformSpace.Completion.mapRingEquiv_apply, UniformSpace.Completion.map_coe
      (conjugateWithAbsRingEquiv_isometry w σ).uniformContinuous, AbsoluteValue.Completion.ofCompletion_coe]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem conjugateCompletionRingEquiv_completionMap
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (b : vK.Completion) :
    conjugateCompletionRingEquiv w.1 σ
        (AbsoluteValue.completionMap vK
          (absoluteValueConjugate w.1 σ)
          (absoluteValueConjugate_extends vK w σ) b) =
      AbsoluteValue.completionMap vK w.1 w.2 b := by
  refine congrFun (f := fun y => conjugateCompletionRingEquiv w.1 σ (AbsoluteValue.completionMap vK
        (absoluteValueConjugate w.1 σ) (absoluteValueConjugate_extends vK w σ) y))
        (g := AbsoluteValue.completionMap vK w.1 w.2) ?_ b
  apply AbsoluteValue.Completion.ext
  · simp only [conjugateCompletionRingEquiv, RingEquiv.trans_apply,
      AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.equiv_apply,
      UniformSpace.Completion.mapRingEquiv_apply]
    exact (AbsoluteValue.Completion.continuous_ofCompletion w.1).comp
      (UniformSpace.Completion.continuous_map.comp
        ((AbsoluteValue.Completion.continuous_toCompletion (absoluteValueConjugate w.1 σ)).comp
          (AbsoluteValue.completionMap_isometry vK _ _).continuous))
  · exact (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous
  intro x
  have hx : (x : vK.Completion) =
      algebraMap K vK.Completion (WithAbs.equiv vK x) := by
    rw [← AbsoluteValue.toCompletion_eq_algebraMap]
    simp
  rw [hx]
  rw [AbsoluteValue.completionMap_coe,
    AbsoluteValue.completionMap_coe]
  change
    conjugateCompletionRingEquiv w.1 σ
        (AbsoluteValue.toCompletion
          (absoluteValueConjugate w.1 σ)
          (algebraMap K L (WithAbs.equiv vK x))) =
      AbsoluteValue.toCompletion w.1
        (algebraMap K L (WithAbs.equiv vK x))
  rw [conjugateCompletionRingEquiv_toCompletion, σ.commutes]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateCompletionRingEquiv_algebraMap
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (b : vK.Completion) :
    letI :
        Algebra vK.Completion
          (absoluteValueConjugate w.1 σ).Completion :=
      AbsoluteValue.completionAlgebra vK
        (absoluteValueConjugate w.1 σ)
        (absoluteValueConjugate_extends vK w σ)
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    conjugateCompletionRingEquiv w.1 σ
        (algebraMap vK.Completion
          (absoluteValueConjugate w.1 σ).Completion b) =
      algebraMap vK.Completion w.1.Completion b :=
  conjugateCompletionRingEquiv_completionMap vK w σ b

noncomputable def conjugateExtensionCompletionRingEquiv
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) :
    (absoluteValueExtensionConjugate vK w σ).1.Completion ≃+*
      w.1.Completion := by
  change
    (absoluteValueConjugate w.1 σ).Completion ≃+*
      w.1.Completion
  exact conjugateCompletionRingEquiv w.1 σ

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem conjugateExtensionCompletionRingEquiv_toCompletion
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (x : L) :
    conjugateExtensionCompletionRingEquiv vK w σ
        (AbsoluteValue.toCompletion
          (absoluteValueExtensionConjugate vK w σ).1 x) =
      AbsoluteValue.toCompletion w.1 (σ x) := by
  change
    conjugateCompletionRingEquiv w.1 σ
        (AbsoluteValue.toCompletion
          (absoluteValueConjugate w.1 σ) x) =
      AbsoluteValue.toCompletion w.1 (σ x)
  exact conjugateCompletionRingEquiv_toCompletion w.1 σ x

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateExtensionCompletionRingEquiv_algebraMap
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (b : vK.Completion) :
    letI :
        Algebra vK.Completion
          (absoluteValueExtensionConjugate vK w σ).1.Completion :=
      AbsoluteValue.completionAlgebra vK
        (absoluteValueExtensionConjugate vK w σ).1
        (absoluteValueExtensionConjugate vK w σ).2
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    conjugateExtensionCompletionRingEquiv vK w σ
        (algebraMap vK.Completion
          (absoluteValueExtensionConjugate vK w σ).1.Completion b) =
      algebraMap vK.Completion w.1.Completion b := by
  let _ :
      Algebra vK.Completion
        (absoluteValueConjugate w.1 σ).Completion :=
    AbsoluteValue.completionAlgebra vK
      (absoluteValueConjugate w.1 σ)
      (absoluteValueConjugate_extends vK w σ)
  let _ : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  change
    conjugateCompletionRingEquiv w.1 σ
        (algebraMap vK.Completion
          (absoluteValueConjugate w.1 σ).Completion b) =
      algebraMap vK.Completion w.1.Completion b
  exact conjugateCompletionRingEquiv_algebraMap vK w σ b

noncomputable def localTensorEvaluation
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    LocalTensorAlgebra (L := L) vK →ₐ[vK.Completion]
      LocalizedCompletion vK w := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    (localizedCompletionEquivCompletion vK hvK w).symm.toAlgHom.comp
      (absoluteValueExtension_localizationTensorHom vK w)

omit [IsGalois K L] in
@[simp]
theorem localTensorEvaluation_tmul
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (b : vK.Completion) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    localTensorEvaluation vK hvK w (b ⊗ₜ[K] x) =
      algebraMap vK.Completion (LocalizedCompletion vK w) b *
        AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 x := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  apply (localizedCompletionEquivCompletion vK hvK w).injective
  rw [map_mul]
  simp only [localTensorEvaluation, AlgHom.coe_comp, Function.comp_apply,
    absoluteValueExtension_localizationTensorHom_tmul]
  rfl

theorem localTensorEvaluation_conjugation_decomposition
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (h : absoluteValueDecompositionGroup K w.1)
    (g : L ≃ₐ[K] L)
    (z : LocalTensorAlgebra (L := L) vK) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    localTensorEvaluation vK hvK w
        (localTensorConjugation vK (h.1 * g) z) =
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w h
        (localTensorEvaluation vK hvK w
          (localTensorConjugation vK g z)) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul b x =>
      rw [localTensorConjugation_tmul,
        localTensorConjugation_tmul,
        localTensorEvaluation_tmul,
        localTensorEvaluation_tmul,
        map_mul,
        (decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK w h).commutes,
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
      rfl

noncomputable def localTensorOrbitHom
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    (LocalTensorAlgebra (L := L) vK)ˣ →*
      LocalPlaceBlock vK hvK w := by
  letI :=
    decompositionGroupLocalUnitsAction vK hvK w
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    { toFun := fun z =>
        ⟨fun g =>
          Units.map
            (localTensorEvaluation vK hvK w).toMonoidHom
            (Units.map
              (localTensorConjugation vK g).toMonoidHom z),
          by
            intro h g
            apply Units.ext
            change
              localTensorEvaluation vK hvK w
                    (localTensorConjugation vK (h.1 * g)
                      (z : LocalTensorAlgebra (L := L) vK)) =
                decompositionGroupEquivAlgebraicLocalizationAut
                  vK hvK w h
                  (localTensorEvaluation vK hvK w
                    (localTensorConjugation vK g
                      (z : LocalTensorAlgebra (L := L) vK)))
            exact
              localTensorEvaluation_conjugation_decomposition
                vK hvK w h g z⟩
      map_one' := by
        apply Subtype.ext
        funext g
        apply Units.ext
        simp
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext g
        apply Units.ext
        simp }

theorem localTensorOrbitHom_smul
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (τ : L ≃ₐ[K] L)
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localTensorUnitsAction (K := K) (L := L) vK
    localTensorOrbitHom vK hvK w (τ • z) =
      τ • localTensorOrbitHom vK hvK w z := by
  let _ :=
    decompositionGroupLocalUnitsAction vK hvK w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ := localTensorUnitsAction (K := K) (L := L) vK
  apply Subtype.ext
  funext g
  apply Units.ext
  change
    localTensorEvaluation vK hvK w
        (localTensorConjugation vK g
          (localTensorConjugation vK τ
            (z : LocalTensorAlgebra (L := L) vK))) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (g * τ)
          (z : LocalTensorAlgebra (L := L) vK))
  rw [localTensorConjugation_mul]

theorem conjugateExtensionCompletionRingEquiv_completionTensorDecomposition_left
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (g : L ≃ₐ[K] L)
    (z : LocalTensorAlgebra (L := L) vK) :
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    conjugateExtensionCompletionRingEquiv vK w g
        (completionTensorDecomposition_left (K := K) (L := L) vK hvK z
          (absoluteValueExtensionConjugate vK w g)) =
      absoluteValueExtension_localizationTensorHom vK w
        (localTensorConjugation vK g z) := by
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, Pi.add_apply] using
        congrArg₂ (· + ·) hx hy
  | tmul b x =>
      rw [completionTensorDecomposition_left_tmul_apply,
        map_mul,
        conjugateExtensionCompletionRingEquiv_algebraMap]
      change
        algebraMap vK.Completion w.1.Completion b *
            conjugateExtensionCompletionRingEquiv vK w g
              (AbsoluteValue.toCompletion
                (absoluteValueExtensionConjugate vK w g).1 x) =
          absoluteValueExtension_localizationTensorHom vK w
            (localTensorConjugation vK g (b ⊗ₜ[K] x))
      rw [conjugateExtensionCompletionRingEquiv_toCompletion,
        localTensorConjugation_tmul,
        absoluteValueExtension_localizationTensorHom_tmul]
      change
        algebraMap vK.Completion w.1.Completion b *
            AbsoluteValue.toCompletion w.1 (g x) =
          algebraMap vK.Completion w.1.Completion b *
            AbsoluteValue.toCompletion w.1 (g x)
      rfl

section RightCosetCoordinates

universe uG uB

variable {G : Type uG} {B : Type uB}
    [Group G] [CommGroup B]
    (H : Subgroup G) [MulDistribMulAction H B]

abbrev InducedRightCosets :=
  Quotient (QuotientGroup.rightRel H)

noncomputable def rightCosetCoefficient (g : G) : H := by
  let q : InducedRightCosets H := Quotient.mk'' g
  refine ⟨g * (Quotient.out q)⁻¹, ?_⟩
  exact QuotientGroup.rightRel_apply.mp
    (Quotient.exact' (Quotient.out_eq' q))

@[simp]
theorem rightCosetCoefficient_mul_out (g : G) :
    (rightCosetCoefficient H g : G) *
        Quotient.out (Quotient.mk'' g :
          InducedRightCosets H) = g := by
  simp [rightCosetCoefficient]

theorem rightCoset_mk_mul_left
    (h : H) (g : G) :
    (Quotient.mk'' (h.1 * g) : InducedRightCosets H) =
      Quotient.mk'' g := by
  apply Quotient.sound'
  rw [QuotientGroup.rightRel_apply]
  simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left,
    one_mul] using H.inv_mem h.2

theorem rightCosetCoefficient_mul_left
    (h : H) (g : G) :
    rightCosetCoefficient H (h.1 * g) =
      h * rightCosetCoefficient H g := by
  apply Subtype.ext
  simp only [rightCosetCoefficient, Subgroup.coe_mul]
  rw [rightCoset_mk_mul_left H h g]
  simp only [mul_assoc]

noncomputable def inducedRightCosetCoordinates :
    InducedModule (B := B) H ≃*
      (InducedRightCosets H → B) where
  toFun f q := f.1 (Quotient.out q)
  invFun b := ⟨fun g =>
      rightCosetCoefficient H g •
        b (Quotient.mk'' g), by
    intro h g
    change
      rightCosetCoefficient H (h.1 * g) •
          b (Quotient.mk'' (h.1 * g)) =
        h •
          (rightCosetCoefficient H g •
            b (Quotient.mk'' g))
    rw [rightCosetCoefficient_mul_left H h g,
      rightCoset_mk_mul_left H h g, mul_smul]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change
      rightCosetCoefficient H g •
          f.1 (Quotient.out
            (Quotient.mk'' g : InducedRightCosets H)) =
        f.1 g
    calc
      rightCosetCoefficient H g •
          f.1 (Quotient.out
            (Quotient.mk'' g : InducedRightCosets H)) =
          f.1 ((rightCosetCoefficient H g : G) *
            Quotient.out
              (Quotient.mk'' g : InducedRightCosets H)) :=
        (f.2 (rightCosetCoefficient H g)
          (Quotient.out
            (Quotient.mk'' g : InducedRightCosets H))).symm
      _ = f.1 g := congrArg f.1
        (rightCosetCoefficient_mul_out H g)
  right_inv b := by
    funext q
    change
      rightCosetCoefficient H (Quotient.out q) •
          b (Quotient.mk'' (Quotient.out q)) =
        b q
    have hq :
        (Quotient.mk'' (Quotient.out q) :
          InducedRightCosets H) = q :=
      Quotient.out_eq' q
    rw [hq]
    have hc :
        rightCosetCoefficient H (Quotient.out q) = 1 := by
      apply Subtype.ext
      simp [rightCosetCoefficient, hq]
    rw [hc, one_smul]
  map_mul' f g := by
    funext q
    rfl

@[simp]
theorem inducedRightCosetCoordinates_apply
    (f : InducedModule (B := B) H)
    (q : InducedRightCosets H) :
    inducedRightCosetCoordinates H f q =
      f.1 (Quotient.out q) :=
  rfl

end RightCosetCoordinates

section ExtensionOrbit

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)


noncomputable def rightCosetExtension
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    AbsoluteValueExtension vK L :=
  absoluteValueExtensionConjugate vK w (Quotient.out q)

omit [FiniteDimensional K L] [IsGalois K L] in
include hvK in
theorem rightCosetExtension_eq_of_mk
    (g : (L ≃ₐ[K] L)) :
    rightCosetExtension vK w
        (Quotient.mk'' g : InducedRightCosets
          (absoluteValueDecompositionGroup K w.1)) =
      absoluteValueExtensionConjugate vK w g := by
  let q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1) := Quotient.mk'' g
  let h : absoluteValueDecompositionGroup K w.1 :=
    rightCosetCoefficient (absoluteValueDecompositionGroup K w.1) g
  have hfix :
      absoluteValueExtensionConjugate vK w h.1 = w :=
    (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w h.1).mp h.2
  have hg :
      h.1 * Quotient.out q = g :=
    rightCosetCoefficient_mul_out
      (absoluteValueDecompositionGroup K w.1) g
  apply Subtype.ext
  ext x
  change w.1 (Quotient.out q x) = w.1 (g x)
  rw [← hg]
  change w.1 (Quotient.out q x) =
    w.1 (h.1 (Quotient.out q x))
  have hp :
      w.1 (h.1 (Quotient.out q x)) =
        w.1 (Quotient.out q x) := by
    have hp' := congrArg
      (fun z : AbsoluteValueExtension vK L =>
        z.1 (Quotient.out q x)) hfix
    change
      w.1 (h.1 (Quotient.out q x)) =
        w.1 (Quotient.out q x) at hp'
    exact hp'
  exact hp.symm

noncomputable def rightCosetExtensionEquiv :
    InducedRightCosets (absoluteValueDecompositionGroup K w.1) ≃
      AbsoluteValueExtension vK L := by
  apply Equiv.ofBijective (rightCosetExtension vK w)
  constructor
  · intro q r hqr
    have hmem :
        Quotient.out r * (Quotient.out q)⁻¹ ∈
          absoluteValueDecompositionGroup K w.1 := by
      rw [mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
        vK hvK w]
      apply Subtype.ext
      ext x
      change
        w.1 (Quotient.out r ((Quotient.out q)⁻¹ x)) =
          w.1 x
      have hp :
          w.1 (Quotient.out q ((Quotient.out q)⁻¹ x)) =
            w.1 (Quotient.out r ((Quotient.out q)⁻¹ x)) := by
        have hp' := congrArg
          (fun z : AbsoluteValueExtension vK L =>
            z.1 ((Quotient.out q)⁻¹ x)) hqr
        change
          w.1 (Quotient.out q ((Quotient.out q)⁻¹ x)) =
            w.1 (Quotient.out r ((Quotient.out q)⁻¹ x))
          at hp'
        exact hp'
      simpa using hp.symm
    have hout :
        (Quotient.mk'' (Quotient.out q) :
          InducedRightCosets
            (absoluteValueDecompositionGroup K w.1)) =
          Quotient.mk'' (Quotient.out r) := by
      apply Quotient.sound'
      exact QuotientGroup.rightRel_apply.mpr hmem
    calc
      q = Quotient.mk'' (Quotient.out q) :=
        (Quotient.out_eq' q).symm
      _ = Quotient.mk'' (Quotient.out r) := hout
      _ = r := Quotient.out_eq' r
  · intro w'
    obtain ⟨g, hg⟩ := absoluteValueConjugacy vK hvK w w'
    refine ⟨Quotient.mk'' g, ?_⟩
    exact (rightCosetExtension_eq_of_mk vK hvK w g).trans hg.symm

omit [FiniteDimensional K L] in
@[simp]
theorem rightCosetExtensionEquiv_apply
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    rightCosetExtensionEquiv vK hvK w q =
      absoluteValueExtensionConjugate
        vK w (Quotient.out q) :=
  rfl

end ExtensionOrbit

section ProductEquivalences

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)

noncomputable def completionProductReindexRightCosets :
    (∀ w' : AbsoluteValueExtension vK L, w'.1.Completionˣ) ≃*
      (∀ q : InducedRightCosets
          (absoluteValueDecompositionGroup K w.1),
        ((rightCosetExtensionEquiv vK hvK w q).1.Completion)ˣ) := by
  let e :=
    Equiv.piCongrLeft'
      (fun w' : AbsoluteValueExtension vK L =>
        w'.1.Completionˣ)
      (rightCosetExtensionEquiv vK hvK w).symm
  exact
    { e with
      map_mul' := by
        intro x y
        funext q
        rfl }

noncomputable def rightCosetCompletionUnitsEquiv
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    ((rightCosetExtensionEquiv vK hvK w q).1.Completion)ˣ ≃*
      w.1.Completionˣ := by
  exact Units.mapEquiv
    (conjugateExtensionCompletionRingEquiv
      vK w (Quotient.out q)).toMulEquiv

omit [FiniteDimensional K L] in
@[simp]
theorem rightCosetCompletionUnitsEquiv_apply_coe
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1))
    (z :
      ((rightCosetExtensionEquiv vK hvK w q).1.Completion)ˣ) :
    ((rightCosetCompletionUnitsEquiv vK hvK w q z :
        w.1.Completionˣ) : w.1.Completion) =
      conjugateExtensionCompletionRingEquiv
        vK w (Quotient.out q)
        (z :
          (rightCosetExtensionEquiv vK hvK w q).1.Completion) :=
  rfl

noncomputable def completionProductUnitsEquivRightCosets :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    (∀ w' : AbsoluteValueExtension vK L, w'.1.Completionˣ) ≃*
      (InducedRightCosets
          (absoluteValueDecompositionGroup K w.1) →
        (LocalizedCompletion vK w)ˣ) := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    (completionProductReindexRightCosets vK hvK w).trans
      ((MulEquiv.piCongrRight fun q : InducedRightCosets
          (absoluteValueDecompositionGroup K w.1) =>
        rightCosetCompletionUnitsEquiv vK hvK w q).trans
        (MulEquiv.piCongrRight fun _ : InducedRightCosets
            (absoluteValueDecompositionGroup K w.1) =>
          (Units.mapEquiv
            (localizedCompletionEquivCompletion
              vK hvK w).toMulEquiv).symm))

@[simp]
theorem completionProductUnitsEquivRightCosets_apply_coe
    (p : ∀ w' : AbsoluteValueExtension vK L,
      w'.1.Completionˣ)
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    ((completionProductUnitsEquivRightCosets vK hvK w p q :
        (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      (localizedCompletionEquivCompletion vK hvK w).symm
        (conjugateExtensionCompletionRingEquiv
          vK w (Quotient.out q)
          ((p (rightCosetExtensionEquiv vK hvK w q) :
              (rightCosetExtensionEquiv vK hvK w q).1.Completionˣ) :
            (rightCosetExtensionEquiv vK hvK w q).1.Completion)) := by
  rfl

noncomputable def completionProductUnitsEquivLocalPlaceBlock :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    (∀ w' : AbsoluteValueExtension vK L, w'.1.Completionˣ) ≃*
      LocalPlaceBlock vK hvK w := by
  letI :=
    decompositionGroupLocalUnitsAction vK hvK w
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    (completionProductUnitsEquivRightCosets vK hvK w).trans
      (inducedRightCosetCoordinates
        (absoluteValueDecompositionGroup K w.1)).symm

noncomputable def localTensorUnitsEquivLocalPlaceBlock :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    (LocalTensorAlgebra (L := L) vK)ˣ ≃*
      LocalPlaceBlock vK hvK w := by
  letI :=
    decompositionGroupLocalUnitsAction vK hvK w
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  exact
    (localTensorUnitsEquivCompletionProduct vK hvK).trans
      (completionProductUnitsEquivLocalPlaceBlock vK hvK w)

theorem localTensorUnitsEquivLocalPlaceBlock_apply_out_coe
    (z : (LocalTensorAlgebra (L := L) vK)ˣ)
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.1)) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    (((localTensorUnitsEquivLocalPlaceBlock vK hvK w z).1
        (Quotient.out q) :
          (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (Quotient.out q)
          (z : LocalTensorAlgebra (L := L) vK)) := by
  let _ :=
    decompositionGroupLocalUnitsAction vK hvK w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  have hcoord :
      inducedRightCosetCoordinates
          (absoluteValueDecompositionGroup K w.1)
          (localTensorUnitsEquivLocalPlaceBlock vK hvK w z) q =
        completionProductUnitsEquivRightCosets vK hvK w
          (localTensorUnitsEquivCompletionProduct vK hvK z) q := by
    change
      inducedRightCosetCoordinates
          (absoluteValueDecompositionGroup K w.1)
          ((inducedRightCosetCoordinates
            (absoluteValueDecompositionGroup K w.1)).symm
            (completionProductUnitsEquivRightCosets vK hvK w
              (localTensorUnitsEquivCompletionProduct vK hvK z))) q =
        completionProductUnitsEquivRightCosets vK hvK w
          (localTensorUnitsEquivCompletionProduct vK hvK z) q
    rw [MulEquiv.apply_symm_apply]
  have hval := congrArg
    (fun u : (LocalizedCompletion vK w)ˣ =>
      (u : LocalizedCompletion vK w)) hcoord
  change
    (((localTensorUnitsEquivLocalPlaceBlock vK hvK w z).1
        (Quotient.out q) :
          (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      ((completionProductUnitsEquivRightCosets vK hvK w
          (localTensorUnitsEquivCompletionProduct vK hvK z) q :
            (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w) at hval
  rw [hval,
    completionProductUnitsEquivRightCosets_apply_coe,
    localTensorUnitsEquivCompletionProduct_apply_coe]
  change
    (localizedCompletionEquivCompletion vK hvK w).symm
        (conjugateExtensionCompletionRingEquiv
          vK w (Quotient.out q)
          (completionTensorDecomposition_left (K := K) (L := L) vK hvK
            (z : LocalTensorAlgebra (L := L) vK)
            (absoluteValueExtensionConjugate
              vK w (Quotient.out q)))) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (Quotient.out q)
          (z : LocalTensorAlgebra (L := L) vK))
  rw [conjugateExtensionCompletionRingEquiv_completionTensorDecomposition_left]
  rfl

theorem localTensorUnitsEquivLocalPlaceBlock_eq_orbitHom_apply
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    localTensorUnitsEquivLocalPlaceBlock vK hvK w z =
      localTensorOrbitHom vK hvK w z := by
  let _ :=
    decompositionGroupLocalUnitsAction vK hvK w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  apply
    (inducedRightCosetCoordinates
      (absoluteValueDecompositionGroup K w.1)).injective
  funext q
  apply Units.ext
  change
    (((localTensorUnitsEquivLocalPlaceBlock vK hvK w z).1
        (Quotient.out q) :
          (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (Quotient.out q)
          (z : LocalTensorAlgebra (L := L) vK))
  exact
    localTensorUnitsEquivLocalPlaceBlock_apply_out_coe
      vK hvK w z q

theorem localTensorUnitsEquivLocalPlaceBlock_smul
    (τ : L ≃ₐ[K] L)
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    letI := localTensorUnitsAction (K := K) (L := L) vK
    localTensorUnitsEquivLocalPlaceBlock vK hvK w (τ • z) =
      τ • localTensorUnitsEquivLocalPlaceBlock vK hvK w z := by
  let _ :=
    decompositionGroupLocalUnitsAction vK hvK w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  let _ := localTensorUnitsAction (K := K) (L := L) vK
  rw [localTensorUnitsEquivLocalPlaceBlock_eq_orbitHom_apply,
    localTensorUnitsEquivLocalPlaceBlock_eq_orbitHom_apply]
  exact localTensorOrbitHom_smul vK hvK w τ z

theorem localTensorUnitsEquivLocalPlaceBlock_symm_smul
    (τ : L ≃ₐ[K] L)
    (f : LocalPlaceBlock vK hvK w) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.1.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
    letI := localTensorUnitsAction (K := K) (L := L) vK
    (localTensorUnitsEquivLocalPlaceBlock vK hvK w).symm
        (τ • f) =
      τ •
        (localTensorUnitsEquivLocalPlaceBlock vK hvK w).symm f := by
  let _ :=
    decompositionGroupLocalUnitsAction vK hvK w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let _ : SMul K w.1.Completion := hK.toSMul
  let _ := AbsoluteValue.completionAlgebra vK w.1 w.2
  let _ : ∀ w' : AbsoluteValueExtension vK L,
      Algebra vK.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra vK w'.1 w'.2
  let _ := localTensorUnitsAction (K := K) (L := L) vK
  apply
    (localTensorUnitsEquivLocalPlaceBlock
      vK hvK w).injective
  rw [MulEquiv.apply_symm_apply,
    localTensorUnitsEquivLocalPlaceBlock_smul,
    MulEquiv.apply_symm_apply]

end ProductEquivalences

end LocalClassFieldTheory
end
end


-- Catalan.Thaine.LiteralNorms
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance normMapsCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

def literalFieldUnitMap (p : ℕ) : (A3.F p)ˣ →* (A3.Bsub p p)ˣ :=
  Units.map (algebraMap (A3.F p) (A3.Bsub p p)).toMonoidHom

def literalNormMap (p : ℕ) : (A3.Bsub p p)ˣ →* (A3.F p)ˣ :=
  Units.map (Algebra.norm (A3.F p))

lemma literalNormMap_apply (p : ℕ) (x : (A3.Bsub p p)ˣ) :
    ((literalNormMap p x : (A3.F p)ˣ) : A3.F p) =
      Algebra.norm (A3.F p) (x : A3.Bsub p p) := rfl

def literalLambdaNorm (p : ℕ) [Fact p.Prime] (x : ℤ) (hp2 : p ≠ 2) : (A3.F p)ˣ :=
  literalNormMap p (A1e.lambdaUnit p (A3.Bsub p p) x hp2)

lemma literalLambdaNorm_apply
    (p : ℕ) [Fact p.Prime] (x : ℤ) (hp2 : p ≠ 2) :
    ((literalLambdaNorm p x hp2 : (A3.F p)ˣ) : A3.F p) =
      Algebra.norm (A3.F p)
        (((x : A3.Bsub p p) - ζ p (A3.Bsub p p)) / (1 - ζ p (A3.Bsub p p))) := rfl

end Catalan.Thaine
end
end

