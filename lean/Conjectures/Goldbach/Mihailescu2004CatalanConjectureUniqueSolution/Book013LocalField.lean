import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book012LocalField

-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueExtension
section
namespace LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel

def integerRingMapOfValuationExtension (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    𝒪[K] →+* 𝒪[L] :=
  algebraMap 𝒪[K] 𝒪[L]

instance integerRingMapOfValuationExtension_isLocalHom (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    IsLocalHom (integerRingMapOfValuationExtension K L) := by
  change IsLocalHom (algebraMap 𝒪[K] 𝒪[L])
  infer_instance

@[simp]
theorem integerRingMapOfValuationExtension_apply (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝒪[K]) :
    integerRingMapOfValuationExtension K L x = algebraMap 𝒪[K] 𝒪[L] x :=
  rfl

def residueFieldMapOfValuationExtension (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    𝓀[K] →+* 𝓀[L] :=
  IsLocalRing.ResidueField.map (integerRingMapOfValuationExtension K L)

theorem residueFieldMapOfValuationExtension_eq_algebraMap (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    residueFieldMapOfValuationExtension K L = algebraMap 𝓀[K] 𝓀[L] :=
  rfl

@[simp]
theorem residueFieldMapOfValuationExtension_residue (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝒪[K]) :
    residueFieldMapOfValuationExtension K L (IsLocalRing.residue 𝒪[K] x) =
      IsLocalRing.residue 𝒪[L] (integerRingMapOfValuationExtension K L x) :=
  rfl

@[simp]
theorem residueField_algebraMap_residue (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝒪[K]) :
    algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] x) =
      IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] x) :=
  rfl

def residueUnitsMapOfValuationExtension (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    𝓀[K]ˣ →* 𝓀[L]ˣ :=
  Units.map (residueFieldMapOfValuationExtension K L)

@[simp]
theorem residueUnitsMapOfValuationExtension_apply (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝓀[K]ˣ) :
    ((residueUnitsMapOfValuationExtension K L u : 𝓀[L]ˣ) : 𝓀[L]) =
      algebraMap 𝓀[K] 𝓀[L] (u : 𝓀[K]) :=
  rfl

theorem residueUnitsMapOfValuationExtension_injective (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Function.Injective (residueUnitsMapOfValuationExtension K L) :=
  Units.map_injective (RingHom.injective (residueFieldMapOfValuationExtension K L))

def integerUnitsMapOfValuationExtension (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    𝒪[K]ˣ →* 𝒪[L]ˣ :=
  Units.map (integerRingMapOfValuationExtension K L).toMonoidHom

@[simp]
theorem integerUnitsMapOfValuationExtension_apply (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝒪[K]ˣ) :
    ((integerUnitsMapOfValuationExtension K L u : 𝒪[L]ˣ) : 𝒪[L]) =
      integerRingMapOfValuationExtension K L (u : 𝒪[K]) :=
  rfl

@[simp]
theorem residueUnitsMap_integerUnitsToResidueUnits (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝒪[K]ˣ) :
    residueUnitsMapOfValuationExtension K L (integerUnitsToResidueUnits K u) =
      integerUnitsToResidueUnits L (integerUnitsMapOfValuationExtension K L u) := by
  ext
  rfl

theorem integerUnitsMapOfValuationExtension_mem_principalUnits_one (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝒪[K]ˣ) (hu : u ∈ principalUnits K 1) :
    integerUnitsMapOfValuationExtension K L u ∈ principalUnits L 1 := by
  rw [← integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one L]
  rw [← residueUnitsMap_integerUnitsToResidueUnits K L u]
  rw [(integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K u).2 hu]
  exact map_one (residueUnitsMapOfValuationExtension K L)

def integerUnitsModPrincipalUnitsMapOfValuationExtension (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    IntegerUnitsModPrincipalUnits K →* IntegerUnitsModPrincipalUnits L :=
  integerUnitsModPrincipalUnitsLift
    ((integerUnitsModPrincipalUnitsMk L).comp
      (integerUnitsMapOfValuationExtension K L))
    (by
      intro u hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        IntegerUnitsModPrincipalUnits_mk_eq_one_iff]
      exact integerUnitsMapOfValuationExtension_mem_principalUnits_one K L u hu)

@[simp]
theorem integerUnitsModPrincipalUnitsMapOfValuationExtension_mk (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsMapOfValuationExtension K L
        (integerUnitsModPrincipalUnitsMk K u) =
      integerUnitsModPrincipalUnitsMk L
        (integerUnitsMapOfValuationExtension K L u) :=
  rfl

theorem integerUnitsModPrincipalUnitsMap_residue_comm (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : IntegerUnitsModPrincipalUnits K) :
    integerUnitsModPrincipalUnitsEquivResidueUnits L
        (integerUnitsModPrincipalUnitsMapOfValuationExtension K L x) =
      residueUnitsMapOfValuationExtension K L
        (integerUnitsModPrincipalUnitsEquivResidueUnits K x) := by
  refine IntegerUnitsModPrincipalUnits.inductionOn
    (motive := fun y =>
      integerUnitsModPrincipalUnitsEquivResidueUnits L
          (integerUnitsModPrincipalUnitsMapOfValuationExtension K L y) =
        residueUnitsMapOfValuationExtension K L
          (integerUnitsModPrincipalUnitsEquivResidueUnits K y))
    x ?_
  intro u
  rw [integerUnitsModPrincipalUnitsMapOfValuationExtension_mk]
  rw [integerUnitsModPrincipalUnitsEquivResidueUnits_mk]
  rw [integerUnitsModPrincipalUnitsEquivResidueUnits_mk]
  exact (residueUnitsMap_integerUnitsToResidueUnits K L u).symm

theorem principalUnits_one_of_integerUnitsMap_mem_principalUnits_one (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    {a : 𝒪[K]ˣ}
    (haL : integerUnitsMapOfValuationExtension K L a ∈ principalUnits L 1) :
    a ∈ principalUnits K 1 := by
  rw [← integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K]
  have hred : integerUnitsToResidueUnits L (integerUnitsMapOfValuationExtension K L a) = 1 :=
    (integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one L _).2 haL
  apply residueUnitsMapOfValuationExtension_injective K L
  rw [residueUnitsMap_integerUnitsToResidueUnits K L a]
  exact hred.trans (map_one (residueUnitsMapOfValuationExtension K L)).symm

def integerUnitsModPrincipalUnitsResidueNormOfValuationExtension (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    IntegerUnitsModPrincipalUnits L →* IntegerUnitsModPrincipalUnits K :=
  (integerUnitsModPrincipalUnitsEquivResidueUnits K).symm.toMonoidHom.comp
    ((Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L]))).comp
      (integerUnitsModPrincipalUnitsEquivResidueUnits L).toMonoidHom)

theorem integerUnitsModPrincipalUnitsResidueNorm_residue (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : IntegerUnitsModPrincipalUnits L) :
    integerUnitsModPrincipalUnitsEquivResidueUnits K
        (integerUnitsModPrincipalUnitsResidueNormOfValuationExtension K L x) =
      Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L]))
        (integerUnitsModPrincipalUnitsEquivResidueUnits L x) := by
  change
    integerUnitsModPrincipalUnitsEquivResidueUnits K
        ((integerUnitsModPrincipalUnitsEquivResidueUnits K).symm
          (Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L]))
            (integerUnitsModPrincipalUnitsEquivResidueUnits L x))) =
      Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L]))
        (integerUnitsModPrincipalUnitsEquivResidueUnits L x)
  exact (integerUnitsModPrincipalUnitsEquivResidueUnits K).apply_symm_apply _

theorem residueUnitsMap_residueField_norm_eq_prod_algEquiv (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝓀[L]ˣ) :
    residueUnitsMapOfValuationExtension K L
        (Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L])) u) =
      Finset.univ.prod (fun τ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] =>
        Units.mapEquiv τ.toMulEquiv u) := by
  ext
  change algebraMap 𝓀[K] 𝓀[L] (Algebra.norm 𝓀[K] (u : 𝓀[L])) =
    ↑(Finset.univ.prod (fun τ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] =>
      Units.mapEquiv τ.toMulEquiv u))
  rw [Algebra.norm_eq_prod_automorphisms]
  simp

theorem integerUnitsModPrincipalUnitsResidueNorm_base_extend_eq_prod_algEquiv
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : IntegerUnitsModPrincipalUnits L) :
    residueUnitsMapOfValuationExtension K L
        (integerUnitsModPrincipalUnitsEquivResidueUnits K
          (integerUnitsModPrincipalUnitsResidueNormOfValuationExtension K L x)) =
      Finset.univ.prod (fun τ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] =>
        Units.mapEquiv τ.toMulEquiv (integerUnitsModPrincipalUnitsEquivResidueUnits L x)) := by
  rw [integerUnitsModPrincipalUnitsResidueNorm_residue]
  exact residueUnitsMap_residueField_norm_eq_prod_algEquiv K L
    (integerUnitsModPrincipalUnitsEquivResidueUnits L x)

theorem residueAlgEquiv_card_eq_finrank (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Nat.card (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) = Module.finrank 𝓀[K] 𝓀[L] :=
  IsGalois.card_aut_eq_finrank (F := 𝓀[K]) (E := 𝓀[L])

theorem maximalIdeal_inertiaDeg_eq_residue_finrank (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    (𝓂[L] : Ideal 𝒪[L]).inertiaDeg 𝒪[K] =
      Module.finrank 𝓀[K] 𝓀[L] := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L])]
  rfl

theorem residueAlgEquiv_card_eq_maximalIdeal_inertiaDeg (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Nat.card (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) =
      (𝓂[L] : Ideal 𝒪[L]).inertiaDeg 𝒪[K] := by
  rw [residueAlgEquiv_card_eq_finrank K L,
    maximalIdeal_inertiaDeg_eq_residue_finrank K L]

theorem integerRing_moduleFinite_of_isIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Module.Finite 𝒪[K] 𝒪[L] :=
  IsIntegralClosure.finite 𝒪[K] K L 𝒪[L]

theorem integerRing_algebra_isIntegral_of_isIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Algebra.IsIntegral 𝒪[K] 𝒪[L] :=
  IsIntegralClosure.isIntegral_algebra 𝒪[K] L

theorem maximalIdeal_ramificationIdx_mul_inertiaDeg_eq_finrank (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    Ideal.ramificationIdx' (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]) *
      (𝓂[L] : Ideal 𝒪[L]).inertiaDeg 𝒪[K] =
        Module.finrank K L := by
  classical
  have := FaithfulSMul.of_field_isFractionRing 𝒪[K] 𝒪[L] K L
  have hp := IsDiscreteValuationRing.not_a_field 𝒪[K]
  have hprimes := IsLocalRing.primesOver_eq (A := 𝒪[L]) hp
  have hq (q : (𝓂[K] : Ideal 𝒪[K]).primesOver 𝒪[L]) :
      (q : Ideal 𝒪[L]) = 𝓂[L] :=
    Set.mem_singleton_iff.mp (hprimes ▸ q.property)
  let : Unique ((𝓂[K] : Ideal 𝒪[K]).primesOver 𝒪[L]) :=
    { default := ⟨𝓂[L], hprimes ▸ Set.mem_singleton _⟩
      uniq := fun q => Subtype.ext (Set.mem_singleton_iff.mp (hprimes ▸ q.property)) }
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp,
    IsFractionRing.finrank_eq 𝒪[K] K 𝒪[L] L]
  simpa only [Fintype.sum_unique, hq] using
    (Ideal.sum_ramification_inertia_eq_finrank (𝓂[K] : Ideal 𝒪[K]) 𝒪[L])

theorem maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    Ideal.ramificationIdx' (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]) *
      Module.finrank 𝓀[K] 𝓀[L] =
        Module.finrank K L := by
  rw [← maximalIdeal_inertiaDeg_eq_residue_finrank K L]
  exact maximalIdeal_ramificationIdx_mul_inertiaDeg_eq_finrank K L

theorem maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Ideal.ramificationIdx' (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]) *
      Module.finrank 𝓀[K] 𝓀[L] =
        Module.finrank K L := by
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    integerRing_moduleFinite_of_isIntegralClosure K L
  exact maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank K L

theorem residue_finrank_eq_finrank_of_ramificationIdx_eq_one_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (h :
      Ideal.ramificationIdx' (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]) = 1) :
    Module.finrank 𝓀[K] 𝓀[L] = Module.finrank K L := by
  have hdegree :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure K L
  rw [h, one_mul] at hdegree
  exact hdegree

theorem residueAlgEquiv_card_eq_finrank_of_ramificationIdx_eq_one_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (h :
      Ideal.ramificationIdx' (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]) = 1) :
    Nat.card (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) = Module.finrank K L := by
  rw [residueAlgEquiv_card_eq_finrank K L,
    residue_finrank_eq_finrank_of_ramificationIdx_eq_one_of_isIntegralClosure K L h]

theorem residueFieldAlgebra_isSeparable_of_valuationExtension (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Algebra.IsSeparable 𝓀[K] 𝓀[L] := by
  infer_instance

theorem residueField_trace_surjective_of_valuationExtension (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Function.Surjective (Algebra.trace 𝓀[K] 𝓀[L]) := by
  let : Algebra.IsSeparable 𝓀[K] 𝓀[L] :=
    residueFieldAlgebra_isSeparable_of_valuationExtension K L
  exact Algebra.trace_surjective 𝓀[K] 𝓀[L]

theorem residueField_units_norm_surjective_of_valuationExtension (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Function.Surjective (Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L]))) := by
  let := Fintype.ofFinite 𝓀[K]
  exact FiniteField.unitsMap_norm_surjective 𝓀[K] 𝓀[L]

theorem residueField_units_norm_surjective_of_valuationExtension_apply
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (u : 𝓀[K]ˣ) :
    ∃ v : 𝓀[L]ˣ, Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L])) v = u :=
  residueField_units_norm_surjective_of_valuationExtension K L u

theorem integerUnitsModPrincipalUnitsResidueNorm_surjective_of_valuationExtension
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Function.Surjective
      (integerUnitsModPrincipalUnitsResidueNormOfValuationExtension K L) := by
  intro y
  obtain ⟨v, hv⟩ := residueField_units_norm_surjective_of_valuationExtension K L
    (integerUnitsModPrincipalUnitsEquivResidueUnits K y)
  refine ⟨(integerUnitsModPrincipalUnitsEquivResidueUnits L).symm v, ?_⟩
  apply (integerUnitsModPrincipalUnitsEquivResidueUnits K).injective
  rw [integerUnitsModPrincipalUnitsResidueNorm_residue]
  exact (congrArg (Units.map (Algebra.norm 𝓀[K] (S := 𝓀[L])))
    ((integerUnitsModPrincipalUnitsEquivResidueUnits L).apply_symm_apply v)).trans hv

end
end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.Units
section
namespace LocalFieldTheory

universe u v

open scoped BigOperators

namespace DiscreteValuationField

structure AntitoneSubgroupFiltration (G : Type u) [Group G] where

  subgroup : ℕ → Subgroup G

  antitone : ∀ {m n : ℕ}, m ≤ n → subgroup n ≤ subgroup m

namespace AntitoneSubgroupFiltration

variable {G : Type u} [Group G] (U : AntitoneSubgroupFiltration G)

def principalUnitSubgroup (n : ℕ) : Subgroup G :=
  U.subgroup n

@[simp] theorem mem_principalUnitSubgroup_iff (n : ℕ) (x : G) :
    x ∈ U.principalUnitSubgroup n ↔ x ∈ U.subgroup n :=
  Iff.rfl

theorem principalUnitSubgroup_antitone {m n : ℕ} (h : m ≤ n) :
    U.principalUnitSubgroup n ≤ U.principalUnitSubgroup m :=
  U.antitone h

theorem mem_of_mem_of_le {m n : ℕ} (h : m ≤ n) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) :
    x ∈ U.principalUnitSubgroup m :=
  U.principalUnitSubgroup_antitone h hx

theorem one_mem_principalUnitSubgroup (n : ℕ) :
    (1 : G) ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).one_mem

theorem principalUnitSubgroup_mul_mem (n : ℕ) {x y : G}
    (hx : x ∈ U.principalUnitSubgroup n)
    (hy : y ∈ U.principalUnitSubgroup n) :
    x * y ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).mul_mem hx hy

theorem principalUnitSubgroup_inv_mem (n : ℕ) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) :
    x⁻¹ ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).inv_mem hx

theorem principalUnitSubgroup_div_mem (n : ℕ) {x y : G}
    (hx : x ∈ U.principalUnitSubgroup n)
    (hy : y ∈ U.principalUnitSubgroup n) :
    x / y ∈ U.principalUnitSubgroup n := by
  simpa [div_eq_mul_inv] using
    U.principalUnitSubgroup_mul_mem n hx (U.principalUnitSubgroup_inv_mem n hy)

theorem principalUnitSubgroup_pow_mem (n : ℕ) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) (m : ℕ) :
    x ^ m ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).pow_mem hx m

theorem principalUnitSubgroup_zpow_mem (n : ℕ) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) (m : ℤ) :
    x ^ m ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).zpow_mem hx m

theorem principalUnitSubgroup_mul_iff_right (n : ℕ) {x u : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    x * u ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  constructor
  · intro hxu
    have h : (x * u) * u⁻¹ ∈ U.principalUnitSubgroup n :=
      U.principalUnitSubgroup_mul_mem n hxu
        (U.principalUnitSubgroup_inv_mem n hu)
    simpa [mul_assoc] using h
  · intro hx
    exact U.principalUnitSubgroup_mul_mem n hx hu

theorem principalUnitSubgroup_mul_iff_left (n : ℕ) {u x : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    u * x ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  constructor
  · intro hux
    have h : u⁻¹ * (u * x) ∈ U.principalUnitSubgroup n :=
      U.principalUnitSubgroup_mul_mem n
        (U.principalUnitSubgroup_inv_mem n hu) hux
    simpa [mul_assoc] using h
  · intro hx
    exact U.principalUnitSubgroup_mul_mem n hu hx

theorem principalUnitSubgroup_div_iff_right (n : ℕ) {x u : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    x / u ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  simpa [div_eq_mul_inv] using
    U.principalUnitSubgroup_mul_iff_right n (x := x) (u := u⁻¹)
      (U.principalUnitSubgroup_inv_mem n hu)

theorem principalUnitSubgroup_div_iff_left (n : ℕ) {u x : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    u / x ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  constructor
  · intro hux
    have h : u⁻¹ * (u / x) ∈ U.principalUnitSubgroup n :=
      U.principalUnitSubgroup_mul_mem n
        (U.principalUnitSubgroup_inv_mem n hu) hux
    have hxinv : x⁻¹ ∈ U.principalUnitSubgroup n := by
      simpa [div_eq_mul_inv, mul_assoc] using h
    simpa using U.principalUnitSubgroup_inv_mem n hxinv
  · intro hx
    exact U.principalUnitSubgroup_div_mem n hu hx

theorem principalUnitSubgroup_div_mem_iff_inv_mul_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    x / y ∈ U.principalUnitSubgroup n ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup n := by
  simpa [div_eq_mul_inv] using
    ((inferInstance : (U.principalUnitSubgroup n).Normal).mem_comm_iff
      (a := x) (b := y⁻¹))

theorem principalUnitSubgroup_inv_mul_mem_iff_div_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    y⁻¹ * x ∈ U.principalUnitSubgroup n ↔
      x / y ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup_div_mem_iff_inv_mul_mem n x y).symm

theorem quotient_principalUnitSubgroup_mk_eq_one_iff
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x = 1 ↔
      x ∈ U.principalUnitSubgroup n := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup n) x

theorem quotient_principalUnitSubgroup_mk_eq_iff_div_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x =
        QuotientGroup.mk' (U.principalUnitSubgroup n) y ↔
      x / y ∈ U.principalUnitSubgroup n := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := U.principalUnitSubgroup n) (x := x) (y := y))

theorem quotient_principalUnitSubgroup_mk_eq_iff_inv_mul_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x =
        QuotientGroup.mk' (U.principalUnitSubgroup n) y ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup n := by
  rw [U.quotient_principalUnitSubgroup_mk_eq_iff_div_mem n x y,
    U.principalUnitSubgroup_div_mem_iff_inv_mul_mem n x y]

def quotient_principalUnitSubgroup_mapOfLe {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    G ⧸ U.principalUnitSubgroup n →*
      G ⧸ U.principalUnitSubgroup m :=
  QuotientGroup.map (U.principalUnitSubgroup n) (U.principalUnitSubgroup m)
    (MonoidHom.id G) (by
      intro x hx
      exact U.mem_of_mem_of_le hmn hx)

@[simp] theorem quotient_principalUnitSubgroup_mapOfLe_apply_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) =
      QuotientGroup.mk x :=
  rfl

@[simp] theorem quotient_principalUnitSubgroup_mapOfLe_apply_mk'
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (U.principalUnitSubgroup m) x :=
  rfl

def principalUnitSubgroupClassInQuotient (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal] :
    Subgroup (G ⧸ U.principalUnitSubgroup n) :=
  Subgroup.map (QuotientGroup.mk' (U.principalUnitSubgroup n))
    (U.principalUnitSubgroup m)

instance principalUnitSubgroupClassInQuotient_normal
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.principalUnitSubgroupClassInQuotient m n).Normal := by
  dsimp [principalUnitSubgroupClassInQuotient]
  infer_instance

theorem mem_principalUnitSubgroupClassInQuotient_iff
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    q ∈ U.principalUnitSubgroupClassInQuotient m n ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q :=
  Iff.rfl

theorem principalUnitSubgroupClassInQuotient_mk_mem
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal] {x : G}
    (hx : x ∈ U.principalUnitSubgroup m) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x ∈
      U.principalUnitSubgroupClassInQuotient m n :=
  Subgroup.mem_map_of_mem
    (QuotientGroup.mk' (U.principalUnitSubgroup n)) hx

def principalUnitSubquotient (m n : ℕ) : Type u :=
  U.principalUnitSubgroup m ⧸
    (U.principalUnitSubgroup n).subgroupOf (U.principalUnitSubgroup m)

instance principalUnitSubquotientGroup
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    Group (U.principalUnitSubquotient m n) := by
  change Group
    (U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m))
  infer_instance

def principalUnitSubquotientConcreteEquiv
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubquotient m n ≃*
      (U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) := by
  change
    (U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) ≃*
      (U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m))
  exact MulEquiv.refl _

instance principalUnitSubquotientCommGroup
    {H : Type u} [CommGroup H] (V : AntitoneSubgroupFiltration H)
    (m n : ℕ) [(V.principalUnitSubgroup n).Normal] :
    CommGroup (V.principalUnitSubquotient m n) :=
  { (inferInstance : Group (V.principalUnitSubquotient m n)) with
    mul_comm := fun x y => by
      apply (V.principalUnitSubquotientConcreteEquiv m n).injective
      simp only [map_mul]
      exact mul_comm _ _ }

def principalUnitSubquotientMk
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubgroup m →* U.principalUnitSubquotient m n := by
  change U.principalUnitSubgroup m →*
    (U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m))
  exact QuotientGroup.mk'
    ((U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m))

@[simp]
theorem principalUnitSubquotientConcreteEquiv_mk
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientConcreteEquiv m n
        (U.principalUnitSubquotientMk m n x) =
      QuotientGroup.mk x :=
  rfl

theorem principalUnitSubquotientMk_surjective
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    Function.Surjective (U.principalUnitSubquotientMk m n) :=
  QuotientGroup.mk'_surjective
    ((U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m))

protected theorem principalUnitSubquotient.inductionOn
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    {motive : U.principalUnitSubquotient m n → Prop}
    (q : U.principalUnitSubquotient m n)
    (h : ∀ x : U.principalUnitSubgroup m,
      motive (U.principalUnitSubquotientMk m n x)) :
    motive q := by
  change motive
    (show U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m) from q)
  refine QuotientGroup.induction_on q ?_
  intro x
  exact h x

def principalUnitSubquotientLift
    {H : Type*} [Group H] (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    (f : U.principalUnitSubgroup m →* H)
    (h : (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m) ≤ f.ker) :
    U.principalUnitSubquotient m n →* H := by
  change
    (U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m)) →* H
  exact QuotientGroup.lift
    ((U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m)) f h

@[simp]
theorem principalUnitSubquotientLift_mk
    {H : Type*} [Group H] (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    (f : U.principalUnitSubgroup m →* H)
    (h : (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m) ≤ f.ker)
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientLift m n f h
        (U.principalUnitSubquotientMk m n x) = f x :=
  rfl

def principalUnitGradedPiece (n : ℕ) : Type u :=
  U.principalUnitSubquotient n (n + 1)

instance principalUnitGradedPieceGroup
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    Group (U.principalUnitGradedPiece n) := by
  change Group (U.principalUnitSubquotient n (n + 1))
  infer_instance

def principalUnitGradedPieceMk
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    U.principalUnitSubgroup n →* U.principalUnitGradedPiece n := by
  change U.principalUnitSubgroup n →*
    U.principalUnitSubquotient n (n + 1)
  exact U.principalUnitSubquotientMk n (n + 1)

def principalUnitGradedPieceEquivSubquotient
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    U.principalUnitGradedPiece n ≃*
      U.principalUnitSubquotient n (n + 1) := by
  change U.principalUnitSubquotient n (n + 1) ≃*
    U.principalUnitSubquotient n (n + 1)
  exact MulEquiv.refl _

noncomputable instance principalUnitGradedPieceFinite
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal]
    [Finite (U.principalUnitSubquotient n (n + 1))] :
    Finite (U.principalUnitGradedPiece n) :=
  Finite.of_equiv (U.principalUnitSubquotient n (n + 1))
    (U.principalUnitGradedPieceEquivSubquotient n).symm.toEquiv

theorem card_principalUnitSubquotient_succ_eq_gradedPiece
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal]
    [Finite (U.principalUnitSubquotient n (n + 1))] :
    Nat.card (U.principalUnitSubquotient n (n + 1)) =
      Nat.card (U.principalUnitGradedPiece n) :=
  Nat.card_congr (U.principalUnitGradedPieceEquivSubquotient n).symm.toEquiv

theorem principalUnitSubquotient_mk_eq_one_iff
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientMk m n x = 1 ↔
      (x : G) ∈ U.principalUnitSubgroup n := by
  change (QuotientGroup.mk x :
      U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) =
    1 ↔ x ∈ (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m)
  exact QuotientGroup.eq_one_iff
    (N := (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m)) x

theorem principalUnitSubquotient_mk_eq_iff_div_mem
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal]
    (x y : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientMk m n x =
      U.principalUnitSubquotientMk m n y ↔
      ((x / y : U.principalUnitSubgroup m) : G) ∈
        U.principalUnitSubgroup n := by
  change (QuotientGroup.mk x :
      U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) =
    QuotientGroup.mk y ↔ _
  simpa [Subgroup.mem_subgroupOf] using
    (QuotientGroup.eq_iff_div_mem
      (N := (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m)) (x := x) (y := y))

theorem principalUnitSubquotient_mk_eq_iff_inv_mul_mem
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal]
    (x y : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientMk m n x =
      U.principalUnitSubquotientMk m n y ↔
      ((y⁻¹ * x : U.principalUnitSubgroup m) : G) ∈
        U.principalUnitSubgroup n := by
  rw [U.principalUnitSubquotient_mk_eq_iff_div_mem x y]
  simpa [div_eq_mul_inv, Subgroup.mem_subgroupOf] using
    ((inferInstance :
      ((U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m)).Normal).mem_comm_iff
        (a := x) (b := y⁻¹))

def principalUnitSubgroupToQuotient {m n : ℕ} (_hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubgroup m →* G ⧸ U.principalUnitSubgroup n :=
  (QuotientGroup.mk' (U.principalUnitSubgroup n)).comp
    (U.principalUnitSubgroup m).subtype

@[simp] theorem principalUnitSubgroupToQuotient_apply
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubgroupToQuotient hmn x =
      QuotientGroup.mk' (U.principalUnitSubgroup n) (x : G) :=
  rfl

theorem principalUnitSubgroupToQuotient_ker_eq
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal] :
    (U.principalUnitSubgroupToQuotient hmn).ker =
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  rw [principalUnitSubgroupToQuotient_apply, QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup n) (x : G)

theorem principalUnitSubgroupToQuotient_range_eq_classInQuotient
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal] :
    (U.principalUnitSubgroupToQuotient hmn).range =
      U.principalUnitSubgroupClassInQuotient m n := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : G), x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

noncomputable def principalUnitSubquotientEquivClassInQuotientOfLe
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubquotient m n ≃*
      U.principalUnitSubgroupClassInQuotient m n :=
  (U.principalUnitSubquotientConcreteEquiv m n).trans
    ((QuotientGroup.quotientMulEquivOfEq
        (U.principalUnitSubgroupToQuotient_ker_eq hmn).symm).trans
      ((QuotientGroup.quotientKerEquivRange
        (U.principalUnitSubgroupToQuotient hmn)).trans
          (MulEquiv.subgroupCongr
            (U.principalUnitSubgroupToQuotient_range_eq_classInQuotient hmn))))

@[simp] theorem coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    ((U.principalUnitSubquotientEquivClassInQuotientOfLe hmn
        (U.principalUnitSubquotientMk m n x) :
      U.principalUnitSubgroupClassInQuotient m n) :
      G ⧸ U.principalUnitSubgroup n) =
      QuotientGroup.mk' (U.principalUnitSubgroup n) (x : G) := by
  simp [principalUnitSubquotientEquivClassInQuotientOfLe]
  rfl

noncomputable def principalUnitGradedPieceEquivClassInQuotient
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    U.principalUnitGradedPiece n ≃*
      U.principalUnitSubgroupClassInQuotient n (n + 1) :=
  (U.principalUnitGradedPieceEquivSubquotient n).trans
    (U.principalUnitSubquotientEquivClassInQuotientOfLe (Nat.le_succ n))

@[simp] theorem coe_principalUnitGradedPieceEquivClassInQuotient_mk
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal]
    (x : U.principalUnitSubgroup n) :
    ((U.principalUnitGradedPieceEquivClassInQuotient n
        (U.principalUnitGradedPieceMk n x) :
      U.principalUnitSubgroupClassInQuotient n (n + 1)) :
      G ⧸ U.principalUnitSubgroup (n + 1)) =
      QuotientGroup.mk' (U.principalUnitSubgroup (n + 1)) (x : G) := by
  exact U.coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
    (Nat.le_succ n) x

theorem quotient_principalUnitSubgroup_mapOfLe_mk_eq_one_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) = 1 ↔
      x ∈ U.principalUnitSubgroup m := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn x]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup m) x

theorem quotient_principalUnitSubgroup_mapOfLe_mk_eq_iff_div_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) =
        U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk y) ↔
      x / y ∈ U.principalUnitSubgroup m := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn x,
    U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn y]
  simpa using
    (QuotientGroup.eq_iff_div_mem
      (N := U.principalUnitSubgroup m) (x := x) (y := y))

theorem quotient_principalUnitSubgroup_mapOfLe_mk_eq_iff_inv_mul_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) =
        U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk y) ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup m := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_mk_eq_iff_div_mem hmn x y,
    U.principalUnitSubgroup_div_mem_iff_inv_mul_mem m x y]

theorem quotient_principalUnitSubgroup_mapOfLe_surjective
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    Function.Surjective (U.quotient_principalUnitSubgroup_mapOfLe hmn) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  exact ⟨QuotientGroup.mk x,
    U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn x⟩

theorem quotient_principalUnitSubgroup_mapOfLe_range_eq_top
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.quotient_principalUnitSubgroup_mapOfLe hmn).range = ⊤ := by
  rw [MonoidHom.range_eq_top]
  exact U.quotient_principalUnitSubgroup_mapOfLe_surjective hmn

theorem quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.quotient_principalUnitSubgroup_mapOfLe hmn).ker =
      U.principalUnitSubgroupClassInQuotient m n := by
  exact (QuotientGroup.ker_map (U.principalUnitSubgroup n)
    (U.principalUnitSubgroup m) (MonoidHom.id G) (by
      intro x hx
      exact U.mem_of_mem_of_le hmn hx)).trans
    (congrArg (Subgroup.map (QuotientGroup.mk' (U.principalUnitSubgroup n)))
      (Subgroup.comap_id (U.principalUnitSubgroup m)))

theorem quotient_principalUnitSubgroup_mapOfLe_mem_classInQuotient
    {l m n : ℕ} (_hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    {q : G ⧸ U.principalUnitSubgroup n}
    (hq : q ∈ U.principalUnitSubgroupClassInQuotient l n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q ∈
      U.principalUnitSubgroupClassInQuotient l m := by
  rcases (U.mem_principalUnitSubgroupClassInQuotient_iff l n q).1 hq with
    ⟨x, hx, hxq⟩
  rw [← hxq, U.quotient_principalUnitSubgroup_mapOfLe_apply_mk']
  exact U.principalUnitSubgroupClassInQuotient_mk_mem hx

def principalUnitClassMapOfLe {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    U.principalUnitSubgroupClassInQuotient l n →*
      U.principalUnitSubgroupClassInQuotient l m :=
  ((U.quotient_principalUnitSubgroup_mapOfLe hmn).domRestrict
      (U.principalUnitSubgroupClassInQuotient l n)).codRestrict
    (U.principalUnitSubgroupClassInQuotient l m)
    (by
      intro q
      exact U.quotient_principalUnitSubgroup_mapOfLe_mem_classInQuotient
        hlm hmn q.property)

@[simp] theorem principalUnitClassMapOfLe_apply {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : U.principalUnitSubgroupClassInQuotient l n) :
    ((U.principalUnitClassMapOfLe hlm hmn q :
      U.principalUnitSubgroupClassInQuotient l m) :
      G ⧸ U.principalUnitSubgroup m) =
      U.quotient_principalUnitSubgroup_mapOfLe hmn
        (q : G ⧸ U.principalUnitSubgroup n) :=
  rfl

theorem principalUnitClassMapOfLe_ker_eq {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.principalUnitClassMapOfLe hlm hmn).ker =
      (U.principalUnitSubgroupClassInQuotient m n).subgroupOf
        (U.principalUnitSubgroupClassInQuotient l n) := by
  ext q
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hq
    have hq' := congrArg Subtype.val hq
    change
      U.quotient_principalUnitSubgroup_mapOfLe hmn
          (q : G ⧸ U.principalUnitSubgroup n) = 1 at hq'
    rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn,
      MonoidHom.mem_ker]
    exact hq'
  · intro hq
    apply Subtype.ext
    change
      U.quotient_principalUnitSubgroup_mapOfLe hmn
          (q : G ⧸ U.principalUnitSubgroup n) = 1
    rw [← MonoidHom.mem_ker,
      U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn]
    exact hq

theorem principalUnitClassMapOfLe_surjective {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    Function.Surjective (U.principalUnitClassMapOfLe hlm hmn) := by
  intro q
  rcases q with ⟨q, hq⟩
  rcases (U.mem_principalUnitSubgroupClassInQuotient_iff l m q).1 hq with
    ⟨x, hx, hxq⟩
  refine ⟨⟨QuotientGroup.mk' (U.principalUnitSubgroup n) x,
    U.principalUnitSubgroupClassInQuotient_mk_mem hx⟩, ?_⟩
  apply Subtype.ext
  rw [U.principalUnitClassMapOfLe_apply, U.quotient_principalUnitSubgroup_mapOfLe_apply_mk']
  exact hxq

noncomputable def principalUnitClassQuotientKerEquivClassOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    U.principalUnitSubgroupClassInQuotient l n ⧸
        (U.principalUnitClassMapOfLe hlm hmn).ker ≃*
      U.principalUnitSubgroupClassInQuotient l m :=
  QuotientGroup.quotientKerEquivOfSurjective
    (U.principalUnitClassMapOfLe hlm hmn)
    (U.principalUnitClassMapOfLe_surjective hlm hmn)

@[simp] theorem principalUnitClassQuotientKerEquivClassOfLe_mk'
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : U.principalUnitSubgroupClassInQuotient l n) :
    U.principalUnitClassQuotientKerEquivClassOfLe hlm hmn
        (QuotientGroup.mk' (U.principalUnitClassMapOfLe hlm hmn).ker q) =
      U.principalUnitClassMapOfLe hlm hmn q := by
  exact QuotientGroup.kerLift_mk (U.principalUnitClassMapOfLe hlm hmn) q

noncomputable def principalUnitClassSubgroupOfEquivClassOfLe {l m n : ℕ}
    (hlm : l ≤ m) [(U.principalUnitSubgroup n).Normal] :
    (U.principalUnitSubgroupClassInQuotient m n).subgroupOf
        (U.principalUnitSubgroupClassInQuotient l n) ≃*
      U.principalUnitSubgroupClassInQuotient m n where
  toFun q :=
    ⟨((q : U.principalUnitSubgroupClassInQuotient l n) :
        G ⧸ U.principalUnitSubgroup n), by
      exact q.property⟩
  invFun q :=
    ⟨⟨(q : G ⧸ U.principalUnitSubgroup n), by
        rcases (U.mem_principalUnitSubgroupClassInQuotient_iff m n
            (q : G ⧸ U.principalUnitSubgroup n)).1 q.property with
          ⟨x, hx, hxq⟩
        exact ⟨x, U.mem_of_mem_of_le hlm hx, hxq⟩⟩, by
      change (q : G ⧸ U.principalUnitSubgroup n) ∈
        U.principalUnitSubgroupClassInQuotient m n
      exact q.property⟩
  left_inv q := by
    ext
    rfl
  right_inv q := by
    ext
    rfl
  map_mul' q r := by
    ext
    rfl

noncomputable def principalUnitClassMapOfLeKerEquivClass {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.principalUnitClassMapOfLe hlm hmn).ker ≃*
      U.principalUnitSubgroupClassInQuotient m n :=
  (MulEquiv.subgroupCongr
      (U.principalUnitClassMapOfLe_ker_eq hlm hmn)).trans
    (U.principalUnitClassSubgroupOfEquivClassOfLe hlm)

theorem card_principalUnitClassInQuotient_eq_mul_of_le {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [Finite (U.principalUnitSubgroupClassInQuotient l n)]
    [Finite (U.principalUnitSubgroupClassInQuotient m n)]
    [Finite (U.principalUnitSubgroupClassInQuotient l m)] :
    Nat.card (U.principalUnitSubgroupClassInQuotient l n) =
      Nat.card (U.principalUnitSubgroupClassInQuotient m n) *
        Nat.card (U.principalUnitSubgroupClassInQuotient l m) := by
  let φ := U.principalUnitClassMapOfLe hlm hmn
  calc
    Nat.card (U.principalUnitSubgroupClassInQuotient l n) =
        Nat.card φ.ker * φ.ker.index := by
          exact (Subgroup.card_mul_index φ.ker).symm
    _ =
        Nat.card (U.principalUnitSubgroupClassInQuotient m n) *
          Nat.card ((U.principalUnitSubgroupClassInQuotient l n) ⧸ φ.ker) := by
          rw [Subgroup.index_eq_card]
          rw [Nat.card_congr
            (U.principalUnitClassMapOfLeKerEquivClass hlm hmn).toEquiv]
    _ =
        Nat.card (U.principalUnitSubgroupClassInQuotient m n) *
          Nat.card (U.principalUnitSubgroupClassInQuotient l m) := by
          rw [Nat.card_congr
            (U.principalUnitClassQuotientKerEquivClassOfLe hlm hmn).toEquiv]

theorem card_principalUnitSubquotient_eq_classInQuotient_of_le
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal]
    [Finite (U.principalUnitSubquotient m n)]
    [Finite (U.principalUnitSubgroupClassInQuotient m n)] :
    Nat.card (U.principalUnitSubquotient m n) =
      Nat.card (U.principalUnitSubgroupClassInQuotient m n) := by
  rw [Nat.card_congr
    (U.principalUnitSubquotientEquivClassInQuotientOfLe hmn).toEquiv]

theorem card_principalUnitSubquotient_self
    (n : ℕ) [(U.principalUnitSubgroup n).Normal]
    [Finite (U.principalUnitSubquotient n n)] :
    Nat.card (U.principalUnitSubquotient n n) = 1 := by
  have htop :
      (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup n) = ⊤ := by
    ext x
    simp
  change Nat.card
    (U.principalUnitSubgroup n ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup n)) = 1
  rw [htop]
  simp

theorem card_principalUnitSubquotient_eq_mul_of_le {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [Finite (U.principalUnitSubquotient l n)]
    [Finite (U.principalUnitSubquotient m n)]
    [Finite (U.principalUnitSubquotient l m)] :
    Nat.card (U.principalUnitSubquotient l n) =
      Nat.card (U.principalUnitSubquotient m n) *
      Nat.card (U.principalUnitSubquotient l m) := by
  let : Finite (U.principalUnitSubgroupClassInQuotient l n) :=
    Finite.of_injective
      (U.principalUnitSubquotientEquivClassInQuotientOfLe
        (le_trans hlm hmn)).symm
      (U.principalUnitSubquotientEquivClassInQuotientOfLe
        (le_trans hlm hmn)).symm.injective
  let : Finite (U.principalUnitSubgroupClassInQuotient m n) :=
    Finite.of_injective
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hmn).symm
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hmn).symm.injective
  let : Finite (U.principalUnitSubgroupClassInQuotient l m) :=
    Finite.of_injective
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hlm).symm
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hlm).symm.injective
  rw [U.card_principalUnitSubquotient_eq_classInQuotient_of_le
      (le_trans hlm hmn)]
  rw [U.card_principalUnitSubquotient_eq_classInQuotient_of_le hmn]
  rw [U.card_principalUnitSubquotient_eq_classInQuotient_of_le hlm]
  exact U.card_principalUnitClassInQuotient_eq_mul_of_le hlm hmn

theorem card_principalUnitSubquotient_eq_prod_gradedPiece
    (hN : ∀ i : ℕ, (U.principalUnitSubgroup i).Normal)
    [∀ i j : ℕ, Finite (U.principalUnitSubquotient i j)]
    (l r : ℕ) :
    Nat.card (U.principalUnitSubquotient l (l + r)) =
      ∏ i ∈ Finset.range r,
        Nat.card (U.principalUnitGradedPiece (l + i)) := by
  induction r with
  | zero =>
      let := hN l
      exact U.card_principalUnitSubquotient_self l
  | succ r ih =>
      let := hN (l + r)
      let := hN ((l + r) + 1)
      calc
        Nat.card (U.principalUnitSubquotient l (l + Nat.succ r)) =
            Nat.card (U.principalUnitSubquotient l ((l + r) + 1)) := by
              rw [Nat.add_succ]
        _ =
            Nat.card (U.principalUnitSubquotient (l + r) ((l + r) + 1)) *
              Nat.card (U.principalUnitSubquotient l (l + r)) := by
              exact U.card_principalUnitSubquotient_eq_mul_of_le
                (Nat.le_add_right l r) (Nat.le_succ (l + r))
        _ =
            Nat.card (U.principalUnitGradedPiece (l + r)) *
              (∏ i ∈ Finset.range r,
                Nat.card (U.principalUnitGradedPiece (l + i))) := by
              rw [ih,
                U.card_principalUnitSubquotient_succ_eq_gradedPiece]
        _ =
            ∏ i ∈ Finset.range (Nat.succ r),
              Nat.card (U.principalUnitGradedPiece (l + i)) := by
              rw [Finset.prod_range_succ]
              rw [Nat.mul_comm]

theorem mem_quotient_principalUnitSubgroup_mapOfLe_ker_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    q ∈ (U.quotient_principalUnitSubgroup_mapOfLe hmn).ker ↔
      q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn]

theorem quotient_principalUnitSubgroup_mapOfLe_eq_one_iff_mem_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q = 1 ↔
      q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [← MonoidHom.mem_ker,
    U.mem_quotient_principalUnitSubgroup_mapOfLe_ker_iff hmn q]

theorem quotient_principalUnitSubgroup_mapOfLe_eq_one_iff_exists_mem_repr
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q = 1 ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_one_iff_mem_classInQuotient
      hmn q,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n q]

theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_div_mem_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      q / r ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn,
    MonoidHom.mem_ker, MonoidHom.map_div, div_eq_one]

theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_exists_mem_div_repr
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q / r := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_iff_div_mem_classInQuotient
      hmn q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (q / r)]

theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_inv_mul_mem_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      r⁻¹ * q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_iff_div_mem_classInQuotient
    hmn q r]
  simpa [div_eq_mul_inv] using
    ((inferInstance :
      (U.principalUnitSubgroupClassInQuotient m n).Normal).mem_comm_iff
        (a := q) (b := r⁻¹))

theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_exists_mem_inv_mul_repr
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = r⁻¹ * q := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_iff_inv_mul_mem_classInQuotient
      hmn q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (r⁻¹ * q)]

theorem quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x ∈
        U.principalUnitSubgroupClassInQuotient m n ↔
      x ∈ U.principalUnitSubgroup m := by
  rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn]
  change
    U.quotient_principalUnitSubgroup_mapOfLe hmn
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) = 1 ↔
      x ∈ U.principalUnitSubgroup m
  rw [U.quotient_principalUnitSubgroup_mapOfLe_apply_mk' hmn x]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup m) x

noncomputable def quotientModuloPrincipalUnitClassEquivQuotientOfLe
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (G ⧸ U.principalUnitSubgroup n) ⧸
        U.principalUnitSubgroupClassInQuotient m n ≃*
      G ⧸ U.principalUnitSubgroup m :=
  QuotientGroup.quotientQuotientEquivQuotient
    (U.principalUnitSubgroup n) (U.principalUnitSubgroup m)
    (U.principalUnitSubgroup_antitone hmn)

@[simp] theorem quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        (QuotientGroup.mk'
          (U.principalUnitSubgroupClassInQuotient m n) q) =
      U.quotient_principalUnitSubgroup_mapOfLe hmn q := by
  change
    QuotientGroup.quotientQuotientEquivQuotientAux
        (U.principalUnitSubgroup n) (U.principalUnitSubgroup m)
        (U.principalUnitSubgroup_antitone hmn) q =
      U.quotient_principalUnitSubgroup_mapOfLe hmn q
  exact
    QuotientGroup.quotientQuotientEquivQuotientAux_mk
      (N := U.principalUnitSubgroup n)
      (M := U.principalUnitSubgroup m)
      (h := U.principalUnitSubgroup_antitone hmn) q

@[simp] theorem quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        (QuotientGroup.mk'
          (U.principalUnitSubgroupClassInQuotient m n)
          (QuotientGroup.mk' (U.principalUnitSubgroup n) x)) =
      QuotientGroup.mk' (U.principalUnitSubgroup m) x := by
  rw [U.quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk hmn,
    U.quotient_principalUnitSubgroup_mapOfLe_apply_mk' hmn x]

@[simp] theorem quotientModuloPrincipalUnitClassEquivQuotientOfLe_symm_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).symm
        (QuotientGroup.mk' (U.principalUnitSubgroup m) x) =
      QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) := by
  apply (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).injective
  calc
    U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        ((U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).symm
          (QuotientGroup.mk' (U.principalUnitSubgroup m) x)) =
      QuotientGroup.mk' (U.principalUnitSubgroup m) x := by
        exact (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).apply_symm_apply _
    _ =
      U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        (QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
          (QuotientGroup.mk' (U.principalUnitSubgroup n) x)) := by
        rw [U.quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk_mk hmn x]

theorem quotientModuloPrincipalUnitClass_mk_eq_one_iff
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q = 1 ↔
      q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff
    (N := U.principalUnitSubgroupClassInQuotient m n) q

theorem quotientModuloPrincipalUnitClass_mk_eq_one_iff_exists_mem_repr
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q = 1 ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_one_iff m n q,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n q]

theorem quotientModuloPrincipalUnitClass_mk_mk_eq_one_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) = 1 ↔
      x ∈ U.principalUnitSubgroup m := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_one_iff m n,
    U.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff hmn x]

theorem quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      q / r ∈ U.principalUnitSubgroupClassInQuotient m n := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := U.principalUnitSubgroupClassInQuotient m n)
      (x := q) (y := r))

theorem quotientModuloPrincipalUnitClass_mk_eq_iff_exists_mem_div_repr
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q / r := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem m n q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (q / r)]

theorem quotientModuloPrincipalUnitClass_mk_eq_iff_inv_mul_mem
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      r⁻¹ * q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem m n q r]
  simpa [div_eq_mul_inv] using
    ((inferInstance :
      (U.principalUnitSubgroupClassInQuotient m n).Normal).mem_comm_iff
        (a := q) (b := r⁻¹))

theorem quotientModuloPrincipalUnitClass_mk_eq_iff_exists_mem_inv_mul_repr
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = r⁻¹ * q := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_inv_mul_mem m n q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (r⁻¹ * q)]

theorem quotientModuloPrincipalUnitClass_mk_mk_eq_iff_div_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) y) ↔
      x / y ∈ U.principalUnitSubgroup m := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem m n]
  rw [← (QuotientGroup.mk' (U.principalUnitSubgroup n)).map_div x y,
    U.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff hmn (x / y)]

theorem quotientModuloPrincipalUnitClass_mk_mk_eq_iff_inv_mul_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) y) ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup m := by
  rw [U.quotientModuloPrincipalUnitClass_mk_mk_eq_iff_div_mem hmn x y,
    U.principalUnitSubgroup_div_mem_iff_inv_mul_mem m x y]

theorem quotient_principalUnitSubgroup_mapOfLe_comp
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [(U.principalUnitSubgroup k).Normal] :
    (U.quotient_principalUnitSubgroup_mapOfLe hkm).comp
        (U.quotient_principalUnitSubgroup_mapOfLe hmn) =
      U.quotient_principalUnitSubgroup_mapOfLe (le_trans hkm hmn) := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotient_principalUnitSubgroup_mapOfLe_apply_mk]

theorem quotient_principalUnitSubgroup_mapOfLe_refl
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.quotient_principalUnitSubgroup_mapOfLe (le_rfl : n ≤ n) =
      MonoidHom.id (G ⧸ U.principalUnitSubgroup n) := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotient_principalUnitSubgroup_mapOfLe_apply_mk]

theorem principalUnitSubgroupClassInQuotient_refl_eq_bot
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubgroupClassInQuotient n n = ⊥ := by
  rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient
      (le_rfl : n ≤ n),
    U.quotient_principalUnitSubgroup_mapOfLe_refl n]
  simp

theorem principalUnitClassMapOfLe_refl
    {l n : ℕ} (hln : l ≤ n) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitClassMapOfLe hln (le_rfl : n ≤ n) =
      MonoidHom.id (U.principalUnitSubgroupClassInQuotient l n) := by
  apply MonoidHom.ext
  intro q
  apply Subtype.ext
  change
    U.quotient_principalUnitSubgroup_mapOfLe (le_rfl : n ≤ n)
        (q : G ⧸ U.principalUnitSubgroup n) =
      (q : G ⧸ U.principalUnitSubgroup n)
  rw [U.quotient_principalUnitSubgroup_mapOfLe_refl n]
  rfl

theorem principalUnitClassMapOfLe_comp
    {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [(U.principalUnitSubgroup l).Normal] :
    (U.principalUnitClassMapOfLe hkl hlm).comp
        (U.principalUnitClassMapOfLe (le_trans hkl hlm) hmn) =
      U.principalUnitClassMapOfLe hkl (le_trans hlm hmn) := by
  apply MonoidHom.ext
  intro q
  apply Subtype.ext
  change
    U.quotient_principalUnitSubgroup_mapOfLe hlm
        (U.quotient_principalUnitSubgroup_mapOfLe hmn
          (q : G ⧸ U.principalUnitSubgroup n)) =
      U.quotient_principalUnitSubgroup_mapOfLe (le_trans hlm hmn)
        (q : G ⧸ U.principalUnitSubgroup n)
  change
    ((U.quotient_principalUnitSubgroup_mapOfLe hlm).comp
        (U.quotient_principalUnitSubgroup_mapOfLe hmn))
      (q : G ⧸ U.principalUnitSubgroup n) =
      U.quotient_principalUnitSubgroup_mapOfLe (le_trans hlm hmn)
        (q : G ⧸ U.principalUnitSubgroup n)
  rw [U.quotient_principalUnitSubgroup_mapOfLe_comp hlm hmn]

end AntitoneSubgroupFiltration

end DiscreteValuationField

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.Norm.Basic
section
namespace LocalFieldTheory

noncomputable section

universe u v

namespace DiscreteValuationField

structure MultiplicativeIntegerValuation (G : Type u) [Group G] where

  val : G → ℤ

  map_one : val 1 = 0

  map_mul : ∀ x y : G, val (x * y) = val x + val y

namespace MultiplicativeIntegerValuation

variable {G : Type u} [Group G] (V : MultiplicativeIntegerValuation G)

@[simp] theorem val_one : V.val (1 : G) = 0 :=
  V.map_one

@[simp] theorem val_mul (x y : G) :
    V.val (x * y) = V.val x + V.val y :=
  V.map_mul x y

def valuationHom : G →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (V.val x)
  map_one' := by
    simp [V.val_one]
  map_mul' x y := by
    rw [V.val_mul, ofAdd_add]

@[simp] theorem valuationHom_apply (x : G) :
    V.valuationHom x = Multiplicative.ofAdd (V.val x) :=
  rfl

theorem mem_valuationHom_ker_iff (x : G) :
    x ∈ V.valuationHom.ker ↔ V.val x = 0 := by
  change V.valuationHom x = 1 ↔ V.val x = 0
  rw [V.valuationHom_apply]
  constructor
  · intro hx
    exact Multiplicative.ofAdd.injective (by simpa using hx)
  · intro hx
    rw [hx]
    simp

@[simp] theorem val_inv (x : G) :
    V.val x⁻¹ = -V.val x := by
  have h := V.map_mul x x⁻¹
  have h' : V.val x + V.val x⁻¹ = 0 := by
    simpa [V.map_one] using h.symm
  exact eq_neg_iff_add_eq_zero.2 (by simpa [add_comm] using h')

@[simp] theorem val_div (x y : G) :
    V.val (x / y) = V.val x - V.val y := by
  rw [div_eq_mul_inv, V.val_mul, V.val_inv, sub_eq_add_neg]

@[simp] theorem val_pow (x : G) (n : ℕ) :
    V.val (x ^ n) = (n : ℤ) * V.val x := by
  induction n with
  | zero =>
      rw [pow_zero, V.val_one]
      simp
  | succ n ih =>
      calc
        V.val (x ^ Nat.succ n) = V.val (x ^ n * x) := by
            rw [pow_succ]
        _ = V.val (x ^ n) + V.val x := V.val_mul _ _
        _ = (n : ℤ) * V.val x + V.val x := by
            rw [ih]
        _ = ((n : ℤ) + 1) * V.val x := by
            rw [add_mul, one_mul]
        _ = (Nat.succ n : ℤ) * V.val x := by
            rw [Nat.cast_succ]

@[simp] theorem val_zpow (x : G) (n : ℤ) :
    V.val (x ^ n) = n * V.val x := by
  cases n with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, V.val_pow]
  | negSucc n =>
      rw [zpow_negSucc, V.val_inv, V.val_pow]
      change -(((n + 1 : ℕ) : ℤ) * V.val x) =
        -(((n + 1 : ℕ) : ℤ)) * V.val x
      rw [neg_mul]

theorem val_inv_eq_zero_of_val_eq_zero {x : G} (hx : V.val x = 0) :
    V.val x⁻¹ = 0 := by
  rw [V.val_inv, hx, neg_zero]

theorem val_div_eq_zero_iff (x y : G) :
    V.val (x / y) = 0 ↔ V.val x = V.val y := by
  rw [V.val_div]
  constructor
  · exact sub_eq_zero.mp
  · exact sub_eq_zero.mpr

theorem val_pow_eq_zero_iff_of_ne_zero (x : G) {n : ℕ} (hn : n ≠ 0) :
    V.val (x ^ n) = 0 ↔ V.val x = 0 := by
  rw [V.val_pow]
  have hn' : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hn
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hn'
  · intro hx
    rw [hx, mul_zero]

theorem val_eq_zero_of_pow_eq_one (x : G) {n : ℕ}
    (hn : n ≠ 0) (hpow : x ^ n = 1) :
    V.val x = 0 := by
  have hv : V.val (x ^ n) = 0 := by rw [hpow, V.val_one]
  exact (V.val_pow_eq_zero_iff_of_ne_zero x hn).1 hv

theorem val_zpow_eq_zero_iff_of_ne_zero (x : G) {n : ℤ} (hn : n ≠ 0) :
    V.val (x ^ n) = 0 ↔ V.val x = 0 := by
  rw [V.val_zpow]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hn
  · intro hx
    rw [hx, mul_zero]

theorem val_eq_zero_of_zpow_eq_one (x : G) {n : ℤ}
    (hn : n ≠ 0) (hpow : x ^ n = 1) :
    V.val x = 0 := by
  have hv : V.val (x ^ n) = 0 := by rw [hpow, V.val_one]
  exact (V.val_zpow_eq_zero_iff_of_ne_zero x hn).1 hv

def zeroSubgroup : Subgroup G where
  carrier := {x | V.val x = 0}
  one_mem' := by simp [V.map_one]
  mul_mem' := by
    intro x y hx hy
    change V.val (x * y) = 0
    rw [V.map_mul, hx, hy, add_zero]
  inv_mem' := by
    intro x hx
    exact V.val_inv_eq_zero_of_val_eq_zero hx

@[simp] theorem mem_zeroSubgroup_iff (x : G) :
    x ∈ V.zeroSubgroup ↔ V.val x = 0 :=
  Iff.rfl

theorem valuationHom_ker_eq_zeroSubgroup :
    V.valuationHom.ker = V.zeroSubgroup := by
  ext x
  rw [V.mem_valuationHom_ker_iff, V.mem_zeroSubgroup_iff]

instance zeroSubgroup_normal : (V.zeroSubgroup).Normal := by
  rw [← V.valuationHom_ker_eq_zeroSubgroup]
  infer_instance

def valueSubgroup : Subgroup (Multiplicative ℤ) :=
  V.valuationHom.range

@[simp] theorem mem_valueSubgroup_iff (n : Multiplicative ℤ) :
    n ∈ V.valueSubgroup ↔ ∃ x : G, V.valuationHom x = n :=
  Iff.rfl

theorem ofAdd_mem_valueSubgroup_iff (n : ℤ) :
    Multiplicative.ofAdd n ∈ V.valueSubgroup ↔ ∃ x : G, V.val x = n := by
  rw [V.mem_valueSubgroup_iff (Multiplicative.ofAdd n)]
  constructor
  · rintro ⟨x, hx⟩
    rw [V.valuationHom_apply] at hx
    exact ⟨x, Multiplicative.ofAdd.injective hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [V.valuationHom_apply, hx]⟩

theorem ofAdd_mem_valueSubgroup_of_exists_val {n : ℤ}
    (hn : ∃ x : G, V.val x = n) :
    Multiplicative.ofAdd n ∈ V.valueSubgroup :=
  (V.ofAdd_mem_valueSubgroup_iff n).2 hn

theorem exists_val_of_ofAdd_mem_valueSubgroup {n : ℤ}
    (hn : Multiplicative.ofAdd n ∈ V.valueSubgroup) :
    ∃ x : G, V.val x = n :=
  (V.ofAdd_mem_valueSubgroup_iff n).1 hn

theorem valuationHom_surjective_iff :
    Function.Surjective V.valuationHom ↔ Function.Surjective V.val := by
  constructor
  · intro hV n
    rcases hV (Multiplicative.ofAdd n) with ⟨x, hx⟩
    rw [V.valuationHom_apply] at hx
    exact ⟨x, Multiplicative.ofAdd.injective hx⟩
  · intro hV n
    rcases hV (Multiplicative.toAdd n) with ⟨x, hx⟩
    exact ⟨x, by rw [V.valuationHom_apply, hx, ofAdd_toAdd]⟩

theorem valueSubgroup_eq_top_of_surjective (hV : Function.Surjective V.val) :
    V.valueSubgroup = ⊤ := by
  ext n
  constructor
  · intro hn
    trivial
  · intro hn
    rcases hV (Multiplicative.toAdd n) with ⟨x, hx⟩
    rw [V.mem_valueSubgroup_iff n]
    exact ⟨x, by rw [V.valuationHom_apply, hx, ofAdd_toAdd]⟩

noncomputable def quotientZeroSubgroupEquivValueSubgroup :
    G ⧸ V.zeroSubgroup ≃* V.valueSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq
      (V.valuationHom_ker_eq_zeroSubgroup).symm).trans
    (QuotientGroup.quotientKerEquivRange V.valuationHom)

@[simp] theorem quotientZeroSubgroupEquivValueSubgroup_mk (x : G) :
    V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) =
      V.valuationHom.rangeRestrict x :=
  rfl

@[simp] theorem coe_quotientZeroSubgroupEquivValueSubgroup_mk (x : G) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
      Multiplicative ℤ) =
      Multiplicative.ofAdd (V.val x) := by
  rw [V.quotientZeroSubgroupEquivValueSubgroup_mk]
  rfl

@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_mk (x : G) :
    Multiplicative.toAdd
      (((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
        Multiplicative ℤ)) = V.val x := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk, toAdd_ofAdd]

@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_div_mk
    (x y : G) :
    Multiplicative.toAdd
      (((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
        Multiplicative ℤ)) = V.val x - V.val y := by
  rw [V.toAdd_quotientZeroSubgroupEquivValueSubgroup_mk, V.val_div]

theorem quotientZeroSubgroup_value_mem_integerMultipleSubgroup_iff
    (d : ℤ) (x : G) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d ↔ d ∣ V.val x := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk,
    ofAdd_mem_integerMultipleSubgroup_iff]

theorem quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_iff
    (d : ℤ) (x y : G) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d ↔
      d ∣ V.val x - V.val y := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk,
    ofAdd_mem_integerMultipleSubgroup_iff, V.val_div]

theorem quotientZeroSubgroup_value_mem_integerMultipleSubgroup_of_dvd_val
    {d : ℤ} {x : G} (hx : d ∣ V.val x) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d :=
  (V.quotientZeroSubgroup_value_mem_integerMultipleSubgroup_iff d x).2 hx

theorem dvd_val_of_quotientZeroSubgroup_value_mem_integerMultipleSubgroup
    {d : ℤ} {x : G}
    (hx :
      ((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
        Multiplicative ℤ) ∈ integerMultipleSubgroup d) :
    d ∣ V.val x :=
  (V.quotientZeroSubgroup_value_mem_integerMultipleSubgroup_iff d x).1 hx

theorem quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_of_dvd
    {d : ℤ} {x y : G} (hxy : d ∣ V.val x - V.val y) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d :=
  (V.quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_iff d x y).2 hxy

theorem dvd_of_quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup
    {d : ℤ} {x y : G}
    (hxy :
      ((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
        Multiplicative ℤ) ∈ integerMultipleSubgroup d) :
    d ∣ V.val x - V.val y :=
  (V.quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_iff d x y).1 hxy

noncomputable def quotientZeroSubgroupEquivMultiplicativeInt
    (hV : Function.Surjective V.val) :
    G ⧸ V.zeroSubgroup ≃* Multiplicative ℤ :=
  V.quotientZeroSubgroupEquivValueSubgroup.trans
    ((MulEquiv.subgroupCongr (V.valueSubgroup_eq_top_of_surjective hV)).trans
      Subgroup.topEquiv)

def IsUniformizer (ϖ : G) : Prop :=
  V.val ϖ = 1

def HasUniformizer : Prop :=
  ∃ ϖ : G, V.IsUniformizer ϖ

theorem hasUniformizer_of_surjective (hV : Function.Surjective V.val) :
    V.HasUniformizer := by
  rcases hV 1 with ⟨ϖ, hϖ⟩
  exact ⟨ϖ, hϖ⟩

theorem exists_uniformizer_of_surjective (hV : Function.Surjective V.val) :
    ∃ ϖ : G, V.IsUniformizer ϖ :=
  V.hasUniformizer_of_surjective hV

@[simp] theorem val_uniformizer_zpow {ϖ : G} (hϖ : V.IsUniformizer ϖ)
    (n : ℤ) :
    V.val (ϖ ^ n) = n := by
  rw [V.val_zpow, hϖ, mul_one]

@[simp] theorem val_uniformizer_pow {ϖ : G} (hϖ : V.IsUniformizer ϖ)
    (n : ℕ) :
    V.val (ϖ ^ n) = (n : ℤ) := by
  simpa using V.val_uniformizer_zpow hϖ (n : ℤ)

theorem uniformizer_zpow_mem_zeroSubgroup_iff {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    ϖ ^ n ∈ V.zeroSubgroup ↔ n = 0 := by
  rw [V.mem_zeroSubgroup_iff, V.val_uniformizer_zpow hϖ n]

theorem uniformizer_pow_mem_zeroSubgroup_iff {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (n : ℕ) :
    ϖ ^ n ∈ V.zeroSubgroup ↔ n = 0 := by
  rw [V.mem_zeroSubgroup_iff, V.val_uniformizer_pow hϖ n]
  exact Int.ofNat_eq_zero

theorem val_surjective_of_uniformizer {ϖ : G} (hϖ : V.IsUniformizer ϖ) :
    Function.Surjective V.val := by
  intro n
  exact ⟨ϖ ^ n, V.val_uniformizer_zpow hϖ n⟩

theorem hasUniformizer_iff_val_surjective :
    V.HasUniformizer ↔ Function.Surjective V.val := by
  constructor
  · rintro ⟨ϖ, hϖ⟩
    exact V.val_surjective_of_uniformizer hϖ
  · exact V.hasUniformizer_of_surjective

theorem valueSubgroup_eq_top_of_uniformizer {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) :
    V.valueSubgroup = ⊤ :=
  V.valueSubgroup_eq_top_of_surjective
    (V.val_surjective_of_uniformizer hϖ)

noncomputable def quotientZeroSubgroupEquivMultiplicativeIntOfUniformizer
    {ϖ : G} (hϖ : V.IsUniformizer ϖ) :
    G ⧸ V.zeroSubgroup ≃* Multiplicative ℤ :=
  V.quotientZeroSubgroupEquivMultiplicativeInt
    (V.val_surjective_of_uniformizer hϖ)

@[simp] theorem coe_quotientZeroSubgroupEquivValueSubgroup_uniformizer_zpow
    {ϖ : G} (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup (ϖ ^ n)) : V.valueSubgroup) :
      Multiplicative ℤ) = Multiplicative.ofAdd n := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk,
    V.val_uniformizer_zpow hϖ n]

@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_uniformizer_zpow
    {ϖ : G} (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    Multiplicative.toAdd
      (((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup (ϖ ^ n)) : V.valueSubgroup) :
        Multiplicative ℤ)) = n := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_uniformizer_zpow hϖ n,
    toAdd_ofAdd]

structure UnitUniformizerDecomposition (ϖ x : G) where

  unitPart : G

  unit_mem : unitPart ∈ V.zeroSubgroup

  exponent : ℤ

  eq_unit_mul_zpow : x = unitPart * ϖ ^ exponent

def HasUnitUniformizerDecomposition (ϖ : G) : Prop :=
  ∀ x : G, Nonempty (V.UnitUniformizerDecomposition ϖ x)

def canonicalUnitUniformizerDecomposition {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    V.UnitUniformizerDecomposition ϖ x where
  unitPart := x * ϖ ^ (-(V.val x))
  unit_mem := by
    rw [V.mem_zeroSubgroup_iff, V.val_mul, V.val_zpow, hϖ]
    ring
  exponent := V.val x
  eq_unit_mul_zpow := by
    calc
      x = x * 1 := by rw [mul_one]
      _ = x * (ϖ ^ (-(V.val x)) * ϖ ^ V.val x) := by
        rw [← zpow_add, neg_add_cancel, zpow_zero]
      _ = (x * ϖ ^ (-(V.val x))) * ϖ ^ V.val x := by
        rw [mul_assoc]

theorem hasUnitUniformizerDecomposition_of_uniformizer {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) :
    V.HasUnitUniformizerDecomposition ϖ := by
  intro x
  exact ⟨V.canonicalUnitUniformizerDecomposition hϖ x⟩

theorem unitUniformizerDecomposition {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    Nonempty (V.UnitUniformizerDecomposition ϖ x) :=
  V.hasUnitUniformizerDecomposition_of_uniformizer hϖ x

theorem exists_zeroSubgroup_mul_uniformizer_zpow {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ ∃ n : ℤ, x = u * ϖ ^ n := by
  rcases V.unitUniformizerDecomposition hϖ x with ⟨d⟩
  exact ⟨d.unitPart, d.unit_mem, d.exponent, d.eq_unit_mul_zpow⟩

theorem exists_zeroSubgroup_mul_uniformizer_zpow_eq {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ u * ϖ ^ V.val x = x := by
  let d := V.canonicalUnitUniformizerDecomposition hϖ x
  exact ⟨d.unitPart, d.unit_mem, d.eq_unit_mul_zpow.symm⟩

theorem val_eq_iff_exists_zeroSubgroup_mul_uniformizer_zpow {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) (n : ℤ) :
    V.val x = n ↔ ∃ u : G, u ∈ V.zeroSubgroup ∧ u * ϖ ^ n = x := by
  constructor
  · intro hx
    refine ⟨x * (ϖ ^ n)⁻¹, ?_, ?_⟩
    · rw [V.mem_zeroSubgroup_iff, V.val_mul, V.val_inv,
        V.val_uniformizer_zpow hϖ n, hx]
      ring
    · rw [mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨u, hu, hux⟩
    rw [← hux, V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu,
      V.val_uniformizer_zpow hϖ n, zero_add]

theorem val_eq_iff_exists_eq_zeroSubgroup_mul_uniformizer_zpow {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) (n : ℤ) :
    V.val x = n ↔ ∃ u : G, u ∈ V.zeroSubgroup ∧ x = u * ϖ ^ n := by
  constructor
  · intro hx
    rcases (V.val_eq_iff_exists_zeroSubgroup_mul_uniformizer_zpow hϖ x n).1 hx
      with ⟨u, hu, hux⟩
    exact ⟨u, hu, hux.symm⟩
  · rintro ⟨u, hu, hx⟩
    rw [hx, V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu,
      V.val_uniformizer_zpow hϖ n]
    ring

namespace UnitUniformizerDecomposition

variable {V : MultiplicativeIntegerValuation G} {ϖ x : G}

@[simp] theorem unitPart_val_zero
    (d : V.UnitUniformizerDecomposition ϖ x) :
    V.val d.unitPart = 0 :=
  (V.mem_zeroSubgroup_iff d.unitPart).1 d.unit_mem

theorem val_eq_exponent (hϖ : V.IsUniformizer ϖ)
    (d : V.UnitUniformizerDecomposition ϖ x) :
    V.val x = d.exponent := by
  calc
    V.val x = V.val (d.unitPart * ϖ ^ d.exponent) := by
      exact congrArg V.val d.eq_unit_mul_zpow
    _ = V.val d.unitPart + V.val (ϖ ^ d.exponent) := by
      rw [V.val_mul]
    _ = 0 + V.val (ϖ ^ d.exponent) := by
      rw [unitPart_val_zero d]
    _ = 0 + d.exponent := by
      rw [V.val_uniformizer_zpow hϖ d.exponent]
    _ = d.exponent := by
      rw [zero_add]

theorem unitPart_eq_mul_inv_zpow
    (d : V.UnitUniformizerDecomposition ϖ x) :
    d.unitPart = x * (ϖ ^ d.exponent)⁻¹ := by
  calc
    d.unitPart =
        (d.unitPart * ϖ ^ d.exponent) * (ϖ ^ d.exponent)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = x * (ϖ ^ d.exponent)⁻¹ := by
      rw [← d.eq_unit_mul_zpow]

theorem unitPart_unique_of_exponent_eq
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x)
    (h : d₁.exponent = d₂.exponent) :
    d₁.unitPart = d₂.unitPart := by
  rw [unitPart_eq_mul_inv_zpow d₁, unitPart_eq_mul_inv_zpow d₂, h]

theorem exponent_unique (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.exponent = d₂.exponent := by
  calc
    d₁.exponent = V.val x := (val_eq_exponent hϖ d₁).symm
    _ = d₂.exponent := val_eq_exponent hϖ d₂

theorem unitPart_unique (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.unitPart = d₂.unitPart :=
  unitPart_unique_of_exponent_eq d₁ d₂ (exponent_unique hϖ d₁ d₂)

theorem val_unit_mul_zpow (hϖ : V.IsUniformizer ϖ)
    {u : G} (hu : u ∈ V.zeroSubgroup) (n : ℤ) :
    V.val (u * ϖ ^ n) = n := by
  rw [V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu,
    V.val_uniformizer_zpow hϖ n, zero_add]

theorem val_uniformizer_zpow (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    V.val (ϖ ^ n) = n :=
  V.val_uniformizer_zpow hϖ n

theorem val_uniformizer_pow (hϖ : V.IsUniformizer ϖ) (n : ℕ) :
    V.val (ϖ ^ n) = (n : ℤ) :=
  V.val_uniformizer_pow hϖ n

theorem exponent_unique_of_unit_mul_eq (hϖ : V.IsUniformizer ϖ)
    {u w : G} (hu : u ∈ V.zeroSubgroup) (hw : w ∈ V.zeroSubgroup)
    {m n : ℤ} (h : u * ϖ ^ m = w * ϖ ^ n) :
    m = n := by
  have hv := congrArg V.val h
  rw [val_unit_mul_zpow hϖ hu m, val_unit_mul_zpow hϖ hw n] at hv
  exact hv

theorem unit_mul_zpow_eq_iff (hϖ : V.IsUniformizer ϖ)
    {u w : G} (hu : u ∈ V.zeroSubgroup) (hw : w ∈ V.zeroSubgroup)
    {m n : ℤ} :
    u * ϖ ^ m = w * ϖ ^ n ↔ u = w ∧ m = n := by
  constructor
  · intro h
    have hmn : m = n :=
      exponent_unique_of_unit_mul_eq hϖ hu hw h
    have huw : u = w := by
      calc
        u = (u * ϖ ^ m) * (ϖ ^ m)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = (w * ϖ ^ n) * (ϖ ^ m)⁻¹ := by
          rw [h]
        _ = (w * ϖ ^ m) * (ϖ ^ m)⁻¹ := by
          rw [hmn]
        _ = w := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨huw, hmn⟩
  · rintro ⟨huw, hmn⟩
    rw [huw, hmn]

theorem unit_mul_zpow_eq_iff_exponent_eq_and_unit_eq
    (hϖ : V.IsUniformizer ϖ)
    {u w : G} (hu : u ∈ V.zeroSubgroup) (hw : w ∈ V.zeroSubgroup)
    {m n : ℤ} :
    u * ϖ ^ m = w * ϖ ^ n ↔ m = n ∧ u = w := by
  rw [unit_mul_zpow_eq_iff hϖ hu hw]
  constructor
  · rintro ⟨huw, hmn⟩
    exact ⟨hmn, huw⟩
  · rintro ⟨hmn, huw⟩
    exact ⟨huw, hmn⟩

end UnitUniformizerDecomposition

theorem uniformizer_exponent_unique {ϖ x : G}
    (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.exponent = d₂.exponent :=
  UnitUniformizerDecomposition.exponent_unique hϖ d₁ d₂

theorem uniformizer_unitPart_unique {ϖ x : G}
    (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.unitPart = d₂.unitPart :=
  UnitUniformizerDecomposition.unitPart_unique hϖ d₁ d₂

theorem valuation_uniformizer_normal_form {ϖ u : G}
    (hϖ : V.IsUniformizer ϖ) (hu : u ∈ V.zeroSubgroup) (n : ℤ) :
    V.val (u * ϖ ^ n) = n :=
  UnitUniformizerDecomposition.val_unit_mul_zpow hϖ hu n

theorem unit_uniformizer_normal_form_eq_iff {ϖ u w : G}
    (hϖ : V.IsUniformizer ϖ) (hu : u ∈ V.zeroSubgroup)
    (hw : w ∈ V.zeroSubgroup) {m n : ℤ} :
    u * ϖ ^ m = w * ϖ ^ n ↔ u = w ∧ m = n :=
  UnitUniformizerDecomposition.unit_mul_zpow_eq_iff hϖ hu hw

theorem zeroSubgroup_mul_mem {x y : G}
    (hx : x ∈ V.zeroSubgroup) (hy : y ∈ V.zeroSubgroup) :
    x * y ∈ V.zeroSubgroup :=
  V.zeroSubgroup.mul_mem hx hy

theorem zeroSubgroup_inv_mem {x : G} (hx : x ∈ V.zeroSubgroup) :
    x⁻¹ ∈ V.zeroSubgroup :=
  V.zeroSubgroup.inv_mem hx

theorem zeroSubgroup_div_mem {x y : G}
    (hx : x ∈ V.zeroSubgroup) (hy : y ∈ V.zeroSubgroup) :
    x / y ∈ V.zeroSubgroup := by
  simpa [div_eq_mul_inv] using
    V.zeroSubgroup_mul_mem hx (V.zeroSubgroup_inv_mem hy)

theorem div_mem_zeroSubgroup_iff (x y : G) :
    x / y ∈ V.zeroSubgroup ↔ V.val x = V.val y := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V (x / y),
    V.val_div_eq_zero_iff]

theorem val_eq_of_div_mem_zeroSubgroup {x y : G}
    (hxy : x / y ∈ V.zeroSubgroup) :
    V.val x = V.val y :=
  (V.div_mem_zeroSubgroup_iff x y).1 hxy

theorem div_mem_zeroSubgroup_of_val_eq {x y : G} (hxy : V.val x = V.val y) :
    x / y ∈ V.zeroSubgroup :=
  (V.div_mem_zeroSubgroup_iff x y).2 hxy

theorem div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup (x y : G) :
    x / y ∈ V.zeroSubgroup ↔ y⁻¹ * x ∈ V.zeroSubgroup := by
  simpa [div_eq_mul_inv] using
    ((inferInstance : (V.zeroSubgroup).Normal).mem_comm_iff
      (a := x) (b := y⁻¹))

theorem inv_mul_mem_zeroSubgroup_iff_div_mem_zeroSubgroup (x y : G) :
    y⁻¹ * x ∈ V.zeroSubgroup ↔ x / y ∈ V.zeroSubgroup :=
  (V.div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup x y).symm

theorem inv_mul_mem_zeroSubgroup_iff (x y : G) :
    y⁻¹ * x ∈ V.zeroSubgroup ↔ V.val x = V.val y := by
  rw [V.inv_mul_mem_zeroSubgroup_iff_div_mem_zeroSubgroup x y,
    V.div_mem_zeroSubgroup_iff x y]

theorem val_eq_of_inv_mul_mem_zeroSubgroup {x y : G}
    (hxy : y⁻¹ * x ∈ V.zeroSubgroup) :
    V.val x = V.val y :=
  (V.inv_mul_mem_zeroSubgroup_iff x y).1 hxy

theorem inv_mul_mem_zeroSubgroup_of_val_eq {x y : G}
    (hxy : V.val x = V.val y) :
    y⁻¹ * x ∈ V.zeroSubgroup :=
  (V.inv_mul_mem_zeroSubgroup_iff x y).2 hxy

theorem quotientZeroSubgroup_mk_eq_iff_div_mem (x y : G) :
    QuotientGroup.mk' V.zeroSubgroup x =
        QuotientGroup.mk' V.zeroSubgroup y ↔
      x / y ∈ V.zeroSubgroup := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := V.zeroSubgroup) (x := x) (y := y))

theorem quotientZeroSubgroup_mk_eq_iff_inv_mul_mem (x y : G) :
    QuotientGroup.mk' V.zeroSubgroup x =
        QuotientGroup.mk' V.zeroSubgroup y ↔
      y⁻¹ * x ∈ V.zeroSubgroup := by
  rw [V.quotientZeroSubgroup_mk_eq_iff_div_mem x y,
    V.div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup x y]

theorem quotientZeroSubgroup_mk_eq_iff_val_eq (x y : G) :
    QuotientGroup.mk' V.zeroSubgroup x =
        QuotientGroup.mk' V.zeroSubgroup y ↔
      V.val x = V.val y := by
  rw [V.quotientZeroSubgroup_mk_eq_iff_div_mem x y,
    V.div_mem_zeroSubgroup_iff x y]

theorem div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq (x y : G) :
    x / y ∈ V.zeroSubgroup ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x := by
  constructor
  · intro hxy
    exact ⟨x / y, hxy, by simp [div_eq_mul_inv, mul_assoc]⟩
  · rintro ⟨u, hu, hux⟩
    have hu_eq : u = x / y := by
      have h := congrArg (fun t : G => t * y⁻¹) hux
      simpa [div_eq_mul_inv, mul_assoc] using h
    simpa [← hu_eq] using hu

theorem exists_zeroSubgroup_mul_eq_of_div_mem_zeroSubgroup
    {x y : G} (hxy : x / y ∈ V.zeroSubgroup) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x :=
  (V.div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq x y).1 hxy

theorem div_mem_zeroSubgroup_of_exists_zeroSubgroup_mul_eq
    {x y : G} (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x) :
    x / y ∈ V.zeroSubgroup :=
  (V.div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq x y).2 hxy

theorem inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq (x y : G) :
    y⁻¹ * x ∈ V.zeroSubgroup ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x := by
  constructor
  · intro hxy
    exact ⟨y⁻¹ * x, hxy, by simp⟩
  · rintro ⟨u, hu, hyu⟩
    have hu_eq : u = y⁻¹ * x := by
      have h := congrArg (fun t : G => y⁻¹ * t) hyu
      simpa [mul_assoc] using h
    simpa [← hu_eq] using hu

theorem exists_mul_zeroSubgroup_eq_of_inv_mul_mem_zeroSubgroup
    {x y : G} (hxy : y⁻¹ * x ∈ V.zeroSubgroup) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x :=
  (V.inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq x y).1 hxy

theorem inv_mul_mem_zeroSubgroup_of_exists_mul_zeroSubgroup_eq
    {x y : G} (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x) :
    y⁻¹ * x ∈ V.zeroSubgroup :=
  (V.inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq x y).2 hxy

theorem val_eq_iff_exists_zeroSubgroup_mul_eq (x y : G) :
    V.val x = V.val y ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x := by
  rw [← V.div_mem_zeroSubgroup_iff x y,
    V.div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq x y]

theorem val_eq_iff_exists_mul_zeroSubgroup_eq (x y : G) :
    V.val x = V.val y ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x := by
  rw [← V.inv_mul_mem_zeroSubgroup_iff x y,
    V.inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq x y]

theorem exists_zeroSubgroup_mul_eq_of_val_eq {x y : G}
    (hxy : V.val x = V.val y) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x :=
  (V.val_eq_iff_exists_zeroSubgroup_mul_eq x y).1 hxy

theorem exists_mul_zeroSubgroup_eq_of_val_eq {x y : G}
    (hxy : V.val x = V.val y) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x :=
  (V.val_eq_iff_exists_mul_zeroSubgroup_eq x y).1 hxy

theorem val_eq_of_exists_zeroSubgroup_mul_eq {x y : G}
    (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x) :
    V.val x = V.val y :=
  (V.val_eq_iff_exists_zeroSubgroup_mul_eq x y).2 hxy

theorem val_eq_of_exists_mul_zeroSubgroup_eq {x y : G}
    (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x) :
    V.val x = V.val y :=
  (V.val_eq_iff_exists_mul_zeroSubgroup_eq x y).2 hxy

theorem val_eq_zero_iff_mem_zeroSubgroup (x : G) :
    V.val x = 0 ↔ x ∈ V.zeroSubgroup :=
  (MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V x).symm

theorem zeroSubgroup_pow_mem {x : G} (hx : x ∈ V.zeroSubgroup) (n : ℕ) :
    x ^ n ∈ V.zeroSubgroup :=
  V.zeroSubgroup.pow_mem hx n

theorem zeroSubgroup_zpow_mem {x : G} (hx : x ∈ V.zeroSubgroup) (n : ℤ) :
    x ^ n ∈ V.zeroSubgroup :=
  V.zeroSubgroup.zpow_mem hx n

theorem zeroSubgroup_pow_mem_iff_of_ne_zero (x : G) {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V (x ^ n),
    MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V x]
  exact V.val_pow_eq_zero_iff_of_ne_zero x hn

theorem zeroSubgroup_zpow_mem_iff_of_ne_zero (x : G) {n : ℤ} (hn : n ≠ 0) :
    x ^ n ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V (x ^ n),
    MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V x]
  exact V.val_zpow_eq_zero_iff_of_ne_zero x hn

theorem zeroSubgroup_mul_iff_right {x u : G} (hu : u ∈ V.zeroSubgroup) :
    x * u ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  constructor
  · intro hxu
    have h : (x * u) * u⁻¹ ∈ V.zeroSubgroup :=
      V.zeroSubgroup_mul_mem hxu (V.zeroSubgroup_inv_mem hu)
    simpa [mul_assoc] using h
  · intro hx
    exact V.zeroSubgroup_mul_mem hx hu

theorem zeroSubgroup_mul_iff_left {u x : G} (hu : u ∈ V.zeroSubgroup) :
    u * x ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  constructor
  · intro hux
    have h : u⁻¹ * (u * x) ∈ V.zeroSubgroup :=
      V.zeroSubgroup_mul_mem (V.zeroSubgroup_inv_mem hu) hux
    simpa [mul_assoc] using h
  · intro hx
    exact V.zeroSubgroup_mul_mem hu hx

theorem zeroSubgroup_div_iff_right {x u : G} (hu : u ∈ V.zeroSubgroup) :
    x / u ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  simpa [div_eq_mul_inv] using
    V.zeroSubgroup_mul_iff_right (x := x) (u := u⁻¹)
      (V.zeroSubgroup_inv_mem hu)

theorem zeroSubgroup_div_iff_left {u x : G} (hu : u ∈ V.zeroSubgroup) :
    u / x ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  rw [V.div_mem_zeroSubgroup_iff,
    (MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V u).1 hu]
  constructor
  · intro h
    exact (V.val_eq_zero_iff_mem_zeroSubgroup x).1 h.symm
  · intro hx
    rw [(V.val_eq_zero_iff_mem_zeroSubgroup x).2 hx]

theorem val_mul_eq_left_of_right_zero {x u : G} (hu : V.val u = 0) :
    V.val (x * u) = V.val x := by
  rw [V.val_mul, hu, add_zero]

theorem val_mul_eq_right_of_left_zero {u x : G} (hu : V.val u = 0) :
    V.val (u * x) = V.val x := by
  rw [V.val_mul, hu, zero_add]

theorem val_zeroSubgroup_mul_zpow {u γ : G}
    (hu : u ∈ V.zeroSubgroup) (n : ℤ) :
    V.val (u * γ ^ n) = n * V.val γ := by
  rw [V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu, V.val_zpow, zero_add]

theorem val_subgroup_mul_zpow_of_le_zeroSubgroup
    (P : Subgroup G) (hP : P ≤ V.zeroSubgroup)
    {u γ : G} (hu : u ∈ P) (n : ℤ) :
    V.val (u * γ ^ n) = n * V.val γ :=
  V.val_zeroSubgroup_mul_zpow (hP hu) n

theorem val_eq_generator_multiple_of_mem_subgroup_mul_zpow
    (P : Subgroup G) (hP : P ≤ V.zeroSubgroup)
    {x u γ : G} (hu : u ∈ P) {n : ℤ}
    (hx : x = u * γ ^ n) :
    V.val x = n * V.val γ := by
  rw [hx]
  exact V.val_subgroup_mul_zpow_of_le_zeroSubgroup P hP hu n

end MultiplicativeIntegerValuation

structure ValuedNorm {G : Type u} {H : Type v} [Group G] [Group H]
    (vG : MultiplicativeIntegerValuation G)
    (vH : MultiplicativeIntegerValuation H) where

  toHom : H →* G

  residueDegree : ℕ

  valuation_formula :
    ∀ x : H, vG.val (toHom x) = (residueDegree : ℤ) * vH.val x

end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.Theory.AbsoluteValues
section
noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

def absoluteValueDist {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) : ℝ :=
  v (x - y)

theorem absoluteValueDist_nonneg
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    0 ≤ absoluteValueDist v x y := by
  exact v.nonneg (x - y)

theorem absoluteValueDist_eq_zero_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    absoluteValueDist v x y = 0 ↔ x = y := by
  change v (x - y) = 0 ↔ x = y
  exact AbsoluteValue.map_sub_eq_zero_iff (abv := v) x y

@[simp]
theorem absoluteValueDist_self
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    absoluteValueDist v x x = 0 := by
  simpa using (absoluteValueDist_eq_zero_iff v x x).mpr rfl

theorem absoluteValueDist_comm
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    absoluteValueDist v x y = absoluteValueDist v y x := by
  simpa [absoluteValueDist] using (AbsoluteValue.map_sub v x y)

theorem absoluteValueDist_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y z : K) :
    absoluteValueDist v x z ≤
      absoluteValueDist v x y + absoluteValueDist v y z := by
  simpa [absoluteValueDist] using v.sub_le x y z

theorem absoluteValueUniformity_basis
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    (@uniformity K v.uniformSpace).HasBasis ((0 : ℝ) < ·)
      (fun ε => {p : K × K | absoluteValueDist v p.2 p.1 < ε}) := by
  simpa [absoluteValueDist] using
    (AbsoluteValue.hasBasis_uniformity (abv := v))

def TrivialAbsoluteValue {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x : K, x ≠ 0 → v x = 1

theorem not_trivialAbsoluteValue_iff_exists_ne_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ¬ TrivialAbsoluteValue v ↔ ∃ x : K, x ≠ 0 ∧ v x ≠ 1 := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro x hx
    by_contra hvx
    exact hnone ⟨x, hx, hvx⟩
  · rintro ⟨x, hx, hvx⟩ htriv
    exact hvx (htriv x hx)

theorem not_trivialAbsoluteValue_iff_isNontrivial
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ¬ TrivialAbsoluteValue v ↔ v.IsNontrivial := by
  exact not_trivialAbsoluteValue_iff_exists_ne_one v

theorem absoluteValue_axioms
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    (∀ x : K, 0 ≤ v x ∧ (v x = 0 ↔ x = 0)) ∧
      (∀ x y : K, v (x * y) = v x * v y) ∧
        ∀ x y : K, v (x + y) ≤ v x + v y := by
  exact ⟨fun x => ⟨v.nonneg x, v.eq_zero⟩, v.map_mul, v.add_le⟩

theorem absoluteValue_finset_sum_le
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (s.sum f) ≤ s.sum (fun i => v (f i)) := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · simp
  · intro i s his ih
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (v.add_le (f i) (s.sum f)).trans
      (by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left ih (v (f i)))

def EquivalentAbsoluteValues {K : Type*} [Field K]
    (v w : AbsoluteValue K ℝ) : Prop :=
  IsHomeomorph (WithAbs.congr v w (.refl K))

theorem equivalentAbsoluteValues_iff_isEquiv
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ v.IsEquiv w :=
  (AbsoluteValue.isEquiv_iff_isHomeomorph v w).symm

theorem equivalentAbsoluteValues_of_isEquiv
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : v.IsEquiv w) :
    EquivalentAbsoluteValues v w :=
  (equivalentAbsoluteValues_iff_isEquiv v w).mpr h

theorem isEquiv_of_equivalentAbsoluteValues
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : EquivalentAbsoluteValues v w) :
    v.IsEquiv w :=
  (equivalentAbsoluteValues_iff_isEquiv v w).mp h

theorem equivalentAbsoluteValues_refl
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v v :=
  equivalentAbsoluteValues_of_isEquiv (AbsoluteValue.IsEquiv.rfl (v := v))

theorem equivalentAbsoluteValues_symm
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : EquivalentAbsoluteValues v w) :
    EquivalentAbsoluteValues w v :=
  equivalentAbsoluteValues_of_isEquiv
    (isEquiv_of_equivalentAbsoluteValues h).symm

theorem equivalentAbsoluteValues_trans
    {K : Type*} [Field K] {v₁ v₂ v₃ : AbsoluteValue K ℝ}
    (h₁₂ : EquivalentAbsoluteValues v₁ v₂)
    (h₂₃ : EquivalentAbsoluteValues v₂ v₃) :
    EquivalentAbsoluteValues v₁ v₃ :=
  equivalentAbsoluteValues_of_isEquiv
    ((isEquiv_of_equivalentAbsoluteValues h₁₂).trans
      (isEquiv_of_equivalentAbsoluteValues h₂₃))

theorem equivalentAbsoluteValues_iff_exists_rpow_eq
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ ∃ s : ℝ, 0 < s ∧ (v · ^ s) = w := by
  exact
    (equivalentAbsoluteValues_iff_isEquiv v w).trans
      (AbsoluteValue.isEquiv_iff_exists_rpow_eq (v := v) (w := w))

theorem equivalentAbsoluteValues_iff_lt_one
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ ∀ x : K, v x < 1 ↔ w x < 1 := by
  exact
    (equivalentAbsoluteValues_iff_isEquiv v w).trans
      (AbsoluteValue.isEquiv_iff_lt_one_iff (v := v) (w := w))

theorem absoluteValueApproximation_exists_separating_element
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j)) :
    ∀ i, ∃ z : K, 1 < v i z ∧ ∀ j, j ≠ i → v j z < 1 := by
  apply AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
  · intro i
    exact (not_trivialAbsoluteValue_iff_isNontrivial (v i)).mp (hnontrivial i)
  · intro i j hij hIsEquiv
    exact
      (hinequiv hij)
        ((equivalentAbsoluteValues_iff_isEquiv (v i) (v j)).mpr hIsEquiv)

theorem absoluteValueApproximation_exists_bump_element
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ) {i : ι} {z : K}
    (hlarge : 1 < v i z)
    (hsmall : ∀ j, j ≠ i → v j z < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : K, v i (e - 1) < ε ∧ ∀ j, j ≠ i → v j e < ε := by
  classical
  let a : K := z⁻¹
  have hz_ne_zero : z ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hlarge
    norm_num at hlarge
  have hi_a_lt_one : v i a < 1 := by
    dsimp [a]
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hlarge
  have hi_tendsto_element :
      Tendsto
        (fun n : ℕ => ((WithAbs.equiv (v i)).symm (1 / (1 + a ^ n)) :
          WithAbs (v i)))
        atTop (𝓝 1) :=
    WithAbs.tendsto_one_div_one_add_pow_nhds_one (v := v i) hi_a_lt_one
  have hi_tendsto :
      Tendsto (fun n : ℕ => v i (1 / (1 + a ^ n) - 1)) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hi_tendsto_element
    simpa [WithAbs.norm_eq_apply_ofAbs] using hnorm
  have hi_eventually :
      ∀ᶠ n : ℕ in atTop, v i (1 / (1 + a ^ n) - 1) < ε :=
    hi_tendsto.eventually (Iio_mem_nhds hε)
  have hothers_eventually :
      ∀ᶠ n : ℕ in atTop, ∀ j, j ≠ i → v j (1 / (1 + a ^ n)) < ε := by
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ hj => (hj hji).elim
    · have hj_a_gt_one : 1 < v j a := by
        dsimp [a]
        rw [map_inv₀]
        exact (one_lt_inv₀ ((v j).pos hz_ne_zero)).mpr (hsmall j hji)
      exact
        ((AbsoluteValue.tendsto_div_one_add_pow_nhds_zero
          (v := v j) hj_a_gt_one).eventually (Iio_mem_nhds hε)).mono
          fun _ hlt _ => hlt
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (hi_eventually.and hothers_eventually)
  refine ⟨1 / (1 + a ^ N), ?_, ?_⟩
  · exact (hN N le_rfl).1
  · intro j hji
    exact (hN N le_rfl).2 j hji

theorem absoluteValueApproximation_exists_bump_family
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ι → K,
      ∀ i, v i (e i - 1) < ε ∧ ∀ j, j ≠ i → v j (e i) < ε := by
  classical
  have hsep :=
    absoluteValueApproximation_exists_separating_element
      (v := v) hnontrivial hinequiv
  choose z hz using hsep
  have hbump :
      ∀ i, ∃ e : K,
        v i (e - 1) < ε ∧ ∀ j, j ≠ i → v j e < ε := by
    intro i
    exact absoluteValueApproximation_exists_bump_element
      (v := v) (i := i) (z := z i) (hz i).1 (hz i).2 hε
  choose e he using hbump
  exact ⟨e, he⟩

theorem absoluteValueApproximation_sum_sub
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a e : ι → K) (i : ι) :
    (∑ j, a j * e j) - a i =
      ∑ j, if j = i then a j * (e j - 1) else a j * e j := by
  classical
  have hsingle : (∑ j : ι, if j = i then a j else 0) = a i := by
    simp
  calc
    (∑ j, a j * e j) - a i
        = (∑ j, a j * e j) - ∑ j, (if j = i then a j else 0) := by
            rw [hsingle]
    _ = ∑ j, (a j * e j - if j = i then a j else 0) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ j, if j = i then a j * (e j - 1) else a j * e j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            by_cases hji : j = i
            · simp [hji, mul_sub]
            · simp [hji]

theorem absoluteValueApproximation_from_weighted_bump_family
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ) (a e : ι → K) {ε δ : ℝ}
    (hεδ : (Fintype.card ι : ℝ) * δ < ε)
    (hdiag : ∀ i, v i (a i) * v i (e i - 1) < δ)
    (hoff : ∀ i j, j ≠ i → v i (a j) * v i (e j) < δ) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  classical
  let x : K := ∑ j, a j * e j
  refine ⟨x, ?_⟩
  intro i
  have hsum_le :
      v i (∑ j, if j = i then a j * (e j - 1) else a j * e j) ≤
        ∑ j, v i (if j = i then a j * (e j - 1) else a j * e j) := by
    simpa using
      absoluteValue_finset_sum_le (v i) Finset.univ
        (fun j => if j = i then a j * (e j - 1) else a j * e j)
  have hterms_le :
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j)) ≤
        ∑ _j : ι, δ := by
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, (v i).map_mul]
      exact le_of_lt (hdiag i)
    · rw [ite_eq_right hji, (v i).map_mul]
      exact le_of_lt (hoff i j hji)
  have hsum_bound :
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j)) < ε := by
    calc
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j))
          ≤ ∑ _j : ι, δ := hterms_le
      _ = (Fintype.card ι : ℝ) * δ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := hεδ
  calc
    v i (x - a i)
        = v i ((∑ j, a j * e j) - a i) := by rfl
    _ = v i (∑ j, if j = i then a j * (e j - 1) else a j * e j) := by
            rw [absoluteValueApproximation_sum_sub a e i]
    _ ≤ ∑ j, v i (if j = i then a j * (e j - 1) else a j * e j) := hsum_le
    _ < ε := hsum_bound

theorem absoluteValueApproximation_exists_coefficient_precision
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ) (a : ι → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, v i (a j) * η < δ := by
  classical
  let C : ℝ := ∑ i : ι, ∑ j : ι, v i (a j)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (v i).nonneg (a j)
  let η : ℝ := δ / (C + 1)
  have hC_add_pos : 0 < C + 1 := by linarith
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos hδ hC_add_pos
  have hC_mul_eta_lt : C * η < δ := by
    have hC_div_lt_one : C / (C + 1) < 1 := by
      exact (div_lt_one hC_add_pos).mpr (by linarith)
    calc
      C * η = δ * (C / (C + 1)) := by
        dsimp [η]
        ring
      _ < δ * 1 := mul_lt_mul_of_pos_left hC_div_lt_one hδ
      _ = δ := by ring
  refine ⟨η, hη_pos, ?_⟩
  intro i j
  have hcoeff_le_inner : v i (a j) ≤ ∑ k : ι, v i (a k) :=
    Finset.single_le_sum
      (fun k _ => (v i).nonneg (a k)) (Finset.mem_univ j)
  have hinner_nonneg :
      ∀ k : ι, 0 ≤ ∑ l : ι, v k (a l) := by
    intro k
    exact Finset.sum_nonneg fun l _ => (v k).nonneg (a l)
  have hinner_le_C : (∑ l : ι, v i (a l)) ≤ C := by
    dsimp [C]
    exact Finset.single_le_sum
      (fun k _ => hinner_nonneg k) (Finset.mem_univ i)
  have hcoeff_le_C : v i (a j) ≤ C :=
    hcoeff_le_inner.trans hinner_le_C
  exact
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hcoeff_le_C (le_of_lt hη_pos))
      hC_mul_eta_lt

theorem absoluteValueApproximation
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j))
    (a : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  classical
  let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hcard_add_pos : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact div_pos hε hcard_add_pos
  have hεδ : (Fintype.card ι : ℝ) * δ < ε := by
    have hcard_div_lt_one :
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 := by
      exact (div_lt_one hcard_add_pos).mpr (by linarith)
    calc
      (Fintype.card ι : ℝ) * δ =
          ε * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
        dsimp [δ]
        ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hcard_div_lt_one hε
      _ = ε := by ring
  obtain ⟨η, hη_pos, hη⟩ :=
    absoluteValueApproximation_exists_coefficient_precision (v := v) (a := a) hδ_pos
  obtain ⟨e, he⟩ :=
    absoluteValueApproximation_exists_bump_family
      (v := v) hnontrivial hinequiv (ε := η) hη_pos
  exact
    absoluteValueApproximation_from_weighted_bump_family
      (v := v) (a := a) (e := e) hεδ
      (fun i => by
        have hmul_le :
            v i (a i) * v i (e i - 1) ≤ v i (a i) * η :=
          mul_le_mul_of_nonneg_left (le_of_lt (he i).1) ((v i).nonneg (a i))
        exact lt_of_le_of_lt hmul_le (hη i i))
      (fun i j hji => by
        have hsmall : v i (e j) < η := (he j).2 i (Ne.symm hji)
        have hmul_le :
            v i (a j) * v i (e j) ≤ v i (a j) * η :=
          mul_le_mul_of_nonneg_left (le_of_lt hsmall) ((v i).nonneg (a j))
        exact lt_of_le_of_lt hmul_le (hη i j))

def NonarchimedeanAbsoluteValue {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C

def ArchimedeanAbsoluteValue {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : Prop :=
  ¬ NonarchimedeanAbsoluteValue v

def StrongTriangle {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x y : K, v (x + y) ≤ max (v x) (v y)

theorem nonarchimedean_iff_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    NonarchimedeanAbsoluteValue v ↔ ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C :=
  Iff.rfl

theorem archimedean_iff_not_nonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ArchimedeanAbsoluteValue v ↔ ¬ NonarchimedeanAbsoluteValue v :=
  Iff.rfl

theorem strong_triangle_iff_isNonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    StrongTriangle v ↔ IsNonarchimedean (v : K → ℝ) :=
  Iff.rfl

theorem nat_le_one_of_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hstrong : StrongTriangle v) (n : ℕ) :
    v (n : K) ≤ 1 := by
  exact ((strong_triangle_iff_isNonarchimedean v).mp hstrong).apply_natCast_le_one
    (by simp) (by simp)

theorem nonarchimedean_of_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hstrong : StrongTriangle v) :
    NonarchimedeanAbsoluteValue v :=
  ⟨1, nat_le_one_of_strong_triangle v hstrong⟩

theorem nat_bound_ge_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) :
    1 ≤ C := by
  simpa using hC 1

theorem add_pow_le_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K) (n : ℕ) :
    v ((x + y) ^ n) ≤
      ((n + 1 : ℕ) : ℝ) * C * (max (v x) (v y)) ^ n := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_nonneg : 0 ≤ C :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans
      (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  have hsum_le :
      v ((Finset.range (n + 1)).sum
          (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) ≤
        (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) :=
    absoluteValue_finset_sum_le v (Finset.range (n + 1))
      (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        v (x ^ m * y ^ (n - m) * (n.choose m : K)) ≤ C * M ^ n := by
    intro m hm
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hxpow : v (x ^ m) ≤ M ^ m := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg x) (le_max_left (v x) (v y)) m
    have hypow : v (y ^ (n - m)) ≤ M ^ (n - m) := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg y) (le_max_right (v x) (v y)) (n - m)
    have hxy :
        v (x ^ m) * v (y ^ (n - m)) ≤ M ^ m * M ^ (n - m) :=
      mul_le_mul hxpow hypow (v.nonneg (y ^ (n - m))) (pow_nonneg hM_nonneg m)
    have hchoose : v ((n.choose m : ℕ) : K) ≤ C := hC (n.choose m)
    calc
      v (x ^ m * y ^ (n - m) * (n.choose m : K))
          = v (x ^ m) * v (y ^ (n - m)) * v ((n.choose m : ℕ) : K) := by
              rw [map_mul, map_mul]
      _ ≤ (M ^ m * M ^ (n - m)) * C := by
              exact mul_le_mul hxy hchoose
                (v.nonneg ((n.choose m : ℕ) : K))
                (mul_nonneg (pow_nonneg hM_nonneg m)
                  (pow_nonneg hM_nonneg (n - m)))
      _ = C * M ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hmle]
              ring
  calc
    v ((x + y) ^ n)
        = v ((Finset.range (n + 1)).sum
            (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) := by
            rw [add_pow]
    _ ≤ (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) := hsum_le
    _ ≤ (Finset.range (n + 1)).sum (fun _m => C * M ^ n) :=
          Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem tendsto_linear_bound_rpow_inv
    {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
      atTop (𝓝 1) := by
  have hCroot :
      Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => C ^ t) 0 :=
      Real.continuousAt_const_rpow hC.ne'
    have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    change Tendsto
      ((fun t : ℝ => C ^ t) ∘ fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 1)
    simpa only [Real.rpow_zero] using hcont.tendsto.comp hzero
  have hshiftReal :
      Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / (1 * x + (-1)))) atTop (𝓝 1) :=
    tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one
  have hshiftNat :
      Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 1) := by
    have hnatshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    refine (hshiftReal.comp hnatshift).congr' ?_
    exact Eventually.of_forall fun n => by
      simp [Nat.cast_add, Nat.cast_one, one_div, add_assoc]
  have htarget :
      Tendsto
        (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 (1 * 1)) := by
    refine (hshiftNat.mul hCroot).congr' ?_
    exact Eventually.of_forall fun n => by
      have hn_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul :=
        (Real.mul_rpow (z := ((n : ℝ)⁻¹)) hn_nonneg (le_of_lt hC)).symm
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  simpa using htarget

theorem add_le_root_bound_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K)
    {n : ℕ} (hn : n ≠ 0) :
    v (x + y) ≤
      ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
        max (v x) (v y) := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  by_cases hMzero : M = 0
  · have hx_le_zero : v x ≤ 0 := by
      simpa [M, hMzero] using (le_max_left (v x) (v y))
    have hy_le_zero : v y ≤ 0 := by
      simpa [M, hMzero] using (le_max_right (v x) (v y))
    have hxzero : x = 0 := (v.eq_zero).mp (le_antisymm hx_le_zero (v.nonneg x))
    have hyzero : y = 0 := (v.eq_zero).mp (le_antisymm hy_le_zero (v.nonneg y))
    simp [hxzero, hyzero]
  · have hpow :
        (v (x + y)) ^ n ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      simpa [map_pow, M] using add_pow_le_of_bounded_nat v hC x y n
    have hright_nonneg :
        0 ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      exact mul_nonneg
        (mul_nonneg (by positivity) (le_of_lt hC_pos))
        (pow_nonneg hM_nonneg n)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hroot :
        v (x + y) ≤
          (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := by
      rw [Real.le_rpow_inv_iff_of_pos (v.nonneg (x + y)) hright_nonneg hn_pos]
      simpa [Real.rpow_natCast] using hpow
    calc
      v (x + y)
          ≤ (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := hroot
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
            have hcoef_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * C :=
              mul_nonneg (by positivity) (le_of_lt hC_pos)
            rw [Real.mul_rpow hcoef_nonneg (pow_nonneg hM_nonneg n)]
            rw [Real.pow_rpow_inv_natCast hM_nonneg hn]
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
            max (v x) (v y) := by
            rfl

theorem strong_triangle_of_nonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : NonarchimedeanAbsoluteValue v) :
    StrongTriangle v := by
  rcases hnonarch with ⟨C, hC⟩
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  intro x y
  let M : ℝ := max (v x) (v y)
  have hlim :
      Tendsto
        (fun n : ℕ =>
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M)
        atTop (𝓝 M) := by
    simpa using
      (tendsto_linear_bound_rpow_inv hC_pos).mul
        (tendsto_const_nhds (x := M))
  have heventually :
      ∀ᶠ n : ℕ in atTop,
        v (x + y) ≤
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
    refine eventually_atTop.2 ⟨1, ?_⟩
    intro n hn
    exact add_le_root_bound_of_bounded_nat
      (v := v) hC x y (n := n) (by omega)
  have hle :
      v (x + y) ≤ M :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim heventually
  simpa [M, StrongTriangle] using hle

theorem nonarchimedean_iff_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    NonarchimedeanAbsoluteValue v ↔ StrongTriangle v :=
  ⟨strong_triangle_of_nonarchimedean v,
    nonarchimedean_of_strong_triangle v⟩

theorem strong_triangle_eq_max_of_ne
    {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hstrong : StrongTriangle v)
    {x y : K} (hxy : v x ≠ v y) :
    v (x + y) = max (v x) (v y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hy_le : v y ≤ v (x + y) := by
      have hbase : v y ≤ max (v (x + y)) (v x) := by
        calc
          v y = v ((x + y) + -x) := by ring_nf
          _ ≤ max (v (x + y)) (v (-x)) := hstrong (x + y) (-x)
          _ = max (v (x + y)) (v x) := by rw [AbsoluteValue.map_neg]
      by_contra hnot
      exact (not_lt_of_ge hbase) (max_lt (lt_of_not_ge hnot) hlt)
    apply le_antisymm
    · simpa [max_eq_right (le_of_lt hlt)] using hstrong x y
    · simpa [max_eq_right (le_of_lt hlt)] using hy_le
  · have hx_le : v x ≤ v (x + y) := by
      have hbase : v x ≤ max (v (x + y)) (v y) := by
        calc
          v x = v ((x + y) + -y) := by ring_nf
          _ ≤ max (v (x + y)) (v (-y)) := hstrong (x + y) (-y)
          _ = max (v (x + y)) (v y) := by rw [AbsoluteValue.map_neg]
      by_contra hnot
      exact (not_lt_of_ge hbase) (max_lt (lt_of_not_ge hnot) hgt)
    apply le_antisymm
    · simpa [max_eq_left (le_of_lt hgt)] using hstrong x y
    · simpa [max_eq_left (le_of_lt hgt)] using hx_le

theorem rat_equivalent_real_or_padic
    (v : AbsoluteValue ℚ ℝ) (hnontrivial : ¬ TrivialAbsoluteValue v) :
    EquivalentAbsoluteValues v Rat.AbsoluteValue.real ∨
      ∃! p : ℕ, ∃ (_ : Fact p.Prime),
        EquivalentAbsoluteValues v (Rat.AbsoluteValue.padic p) := by
  have hv : v.IsNontrivial :=
    (not_trivialAbsoluteValue_iff_isNontrivial v).mp hnontrivial
  rcases Rat.AbsoluteValue.equiv_real_or_padic v hv with hreal | hpadic
  · exact .inl (equivalentAbsoluteValues_of_isEquiv hreal)
  · refine .inr ?_
    rcases hpadic with ⟨p, hp, hpuniq⟩
    refine ⟨p, ?_, ?_⟩
    · rcases hp with ⟨hpPrime, hpEquiv⟩
      exact
        ⟨hpPrime,
          equivalentAbsoluteValues_of_isEquiv hpEquiv⟩
    · intro q hq
      rcases hq with ⟨hqPrime, hqEquiv⟩
      exact
        hpuniq q
          ⟨hqPrime,
            isEquiv_of_equivalentAbsoluteValues hqEquiv⟩

end Valuations
end LubinTate
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.Hilbert90
section
namespace LocalClassFieldTheory

open CyclicCohomology

noncomputable section

theorem unitsTateHminusOne_card_eq_one
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (g : Gal(L / K)) (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g) :
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1 := by
  calc
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) =
        Nat.card (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) :=
      Nat.card_congr
        (unitsH1IsoTateHminusOne K L g hg).symm.toLinearEquiv.toEquiv
    _ = 1 := Nat.card_unique

end
end LocalClassFieldTheory
end

