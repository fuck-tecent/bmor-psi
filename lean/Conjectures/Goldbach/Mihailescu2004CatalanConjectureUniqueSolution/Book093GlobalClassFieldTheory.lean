import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book086GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book087GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book088GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book089AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ValuedFieldTheory.Ramification.HilbertRamification.RamificationDepth
section
noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

theorem addVal_valuationSubringAutOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) (a : target.valuationSubring) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a) =
      IsDiscreteValuationRing.addVal target.valuationSubring a :=
  IsDiscreteValuationRing.addVal_ringEquiv
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma) a

theorem valuationSubringAutOfUniqueExtension_mul_sub_eq
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) (sigma tau : Gal(L/K)) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) a - a =
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau a - a) +
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a) := by
  rw [valuationSubringAutOfUniqueExtension_mul_apply, map_sub]
  ring

theorem ramificationNumberOfUniqueExtension_mul_ge_min
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) (sigma tau : Gal(L/K)) :
    min
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a sigma)
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a tau) ≤
      ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (sigma * tau) := by
  simp only [ramificationNumberOfUniqueExtension]
  rw [valuationSubringAutOfUniqueExtension_mul_sub_eq
    (base := base) (target := target) huniq]
  rw [← addVal_valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq sigma
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq tau a - a)]
  simpa [min_comm] using
    (IsDiscreteValuationRing.addVal_add
      (R := target.valuationSubring)
      (a := valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau a - a))
      (b := valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma a - a))

theorem ramificationNumberOfUniqueExtension_mul_eq_min_of_ne
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) {sigma tau : Gal(L/K)}
    (hne : ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a sigma ≠
        ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a tau) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (sigma * tau) =
      min
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a sigma)
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a tau) := by
  change IsDiscreteValuationRing.addVal target.valuationSubring
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq (sigma * tau) a - a) = _
  rw [valuationSubringAutOfUniqueExtension_mul_sub_eq
    (base := base) (target := target) huniq]
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq tau a - a)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma a - a) := by
    rw [addVal_valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq]
    exact fun h => hne h.symm
  rw [(IsDiscreteValuationRing.addVal target.valuationSubring).map_add_of_distinct_val
    hdistinct]
  rw [addVal_valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq]
  exact min_comm _ _

theorem ramificationNumberOfUniqueExtension_eq_top_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {a : target.valuationSubring}
    (ha : Algebra.adjoin base.valuationSubring
      ({a} : Set target.valuationSubring) = ⊤)
    (sigma : Gal(L/K)) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma = ⊤ ↔ sigma = 1 := by
  constructor
  · intro htop
    have hafix : valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma a = a := by
      have hzero : valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a = 0 :=
        (IsDiscreteValuationRing.addVal_eq_top_iff).1 htop
      exact sub_eq_zero.mp hzero
    have hfix : ∀ b : target.valuationSubring,
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma b = b := by
      have heq :
          (valuationSubringAlgEquivOfUniqueExtension
            (base := base) (target := target) huniq sigma).toAlgHom =
            AlgHom.id base.valuationSubring target.valuationSubring := by
        apply AlgHom.ext_of_adjoin_eq_top ha
        intro b hb
        simpa only [Set.mem_singleton_iff] using hb ▸ hafix
      intro b
      exact DFunLike.congr_fun heq b
    apply AlgEquiv.ext
    intro y
    let : IsFractionRing target.valuationSubring L :=
      target.valuationSubring_isFractionRing
    obtain ⟨b, c, _hc, hy⟩ :=
      IsFractionRing.div_surjective (A := target.valuationSubring) y
    have hsigmab : sigma (b : L) = (b : L) :=
      congrArg Subtype.val (hfix b)
    have hsigmac : sigma (c : L) = (c : L) :=
      congrArg Subtype.val (hfix c)
    rw [← hy]
    change sigma ((b : L) / (c : L)) = (b : L) / (c : L)
    rw [map_div₀, hsigmab, hsigmac]
  · rintro rfl
    exact ramificationNumberOfUniqueExtension_one
      (base := base) (target := target) huniq a

theorem ramificationNumberOfUniqueExtension_conj
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {a : target.valuationSubring}
    (ha : Algebra.adjoin base.valuationSubring
      ({a} : Set target.valuationSubring) = ⊤)
    (sigma tau : Gal(L/K)) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (tau * sigma * tau⁻¹) =
      ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma := by
  let b := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq tau⁻¹ a
  have hb : Algebra.adjoin base.valuationSubring
      ({b} : Set target.valuationSubring) = ⊤ := by
    let e := (valuationSubringAlgEquivOfUniqueExtension
      (base := base) (target := target) huniq tau⁻¹).toAlgHom
    have hmap :
        (Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring)).map e =
        Algebra.adjoin base.valuationSubring
          ({b} : Set target.valuationSubring) := by
      simp [b, e, valuationSubringAlgEquivOfUniqueExtension]
    rw [← hmap, ha, Algebra.map_top]
    change e.range = ⊤
    apply (AlgHom.range_eq_top e).2
    exact (valuationSubringAlgEquivOfUniqueExtension
      (base := base) (target := target) huniq tau⁻¹).surjective
  calc
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (tau * sigma * tau⁻¹) =
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma b - b)) := by
          simp [ramificationNumberOfUniqueExtension, b,
            valuationSubringAutOfUniqueExtension_mul_apply, map_sub]
    _ = ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq b sigma := by
      rw [addVal_valuationSubringAutOfUniqueExtension]
      rfl
    _ = ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma :=
      ramificationNumberOfUniqueExtension_eq_of_adjoin_eq_top
        (base := base) (target := target) huniq hb ha sigma

variable [FiniteDimensional K L] [IsGalois K L]
variable [Algebra.IsSeparable base.residueField target.residueField]

def ramificationNumberDepthOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target) :
    RamificationTheory.DiscreteValuationField.HerbrandGroupTheory.NonarchimedeanDepth Gal(L/K) where
  depth := intrinsicRamificationNumberOfUniqueExtension
    (base := base) (target := target) huniq
  depth_eq_top_iff := by
    intro sigma
    exact ramificationNumberOfUniqueExtension_eq_top_iff
      (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
        (base := base) (target := target) huniq) sigma
  depth_mul_ge_min := ramificationNumberOfUniqueExtension_mul_ge_min
    (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension
        (base := base) (target := target) huniq)
  depth_mul_eq_min_of_ne := ramificationNumberOfUniqueExtension_mul_eq_min_of_ne
    (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension
        (base := base) (target := target) huniq)
  depth_conj := fun gamma sigma => ramificationNumberOfUniqueExtension_conj
    (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
        (base := base) (target := target) huniq) sigma gamma

@[simp] theorem ramificationNumberDepthOfUniqueExtension_depth
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) :
    (ramificationNumberDepthOfUniqueExtension
      (base := base) (target := target) huniq).depth sigma =
      intrinsicRamificationNumberOfUniqueExtension
        (base := base) (target := target) huniq sigma :=
  rfl

end Higher
end RamificationTheory.HilbertRamification
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.PrimeSet
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

noncomputable def sUnitKummerPrimeSet
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Finset.univ.image
    (sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)

@[simp]
theorem sUnitKummerPrimeSet_card
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S).card =
        sUnitKummerPrimeCount
          (K := K) E n hmu r S := by
  rw [sUnitKummerPrimeSet,
    Finset.card_image_of_injective Finset.univ
      (sUnitKummerChosenBasePlaces_injective
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S),
    Finset.card_univ, Fintype.card_fin]

theorem sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Disjoint
      (sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S)
      (enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S) := by
  rw [Finset.disjoint_left]
  intro w hwT hwS
  rw [sUnitKummerPrimeSet, Finset.mem_image] at hwT
  obtain ⟨i, -, hi⟩ := hwT
  subst w
  exact
    sUnitKummerChosenBasePlaces_not_mem_avoided
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
      (enlargeByFiniteKummerRadicalSupport_subset_sUnitKummerAvoidedBasePlaces
        (K := K) (Omega := Omega) E n hmu S hwS)

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitExtension
section

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

noncomputable instance
    rationalAbstractTowerClassGroupCommGroup
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    CommGroup (TowerRelativeIdeleGroup.ClassGroup ℚ F E) := by
  letI : CommGroup (TowerRelativeIdeleGroup ℚ F E) :=
    inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (TowerRelativeIdeleGroup.principalSubgroup ℚ F E)

noncomputable instance
    rationalAbstractTowerClassGroupMul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    Mul (TowerRelativeIdeleGroup.ClassGroup ℚ F E) :=
  (rationalAbstractTowerClassGroupCommGroup F E).toMul

noncomputable instance
    rationalAbstractTowerClassGroupMulOneClass
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    MulOneClass (TowerRelativeIdeleGroup.ClassGroup ℚ F E) :=
  (rationalAbstractTowerClassGroupCommGroup F E).toMulOneClass

noncomputable instance
    rationalAbstractRelativeClassGroupCommGroup
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    CommGroup (RelativeIdeleGroup.ClassGroup F E) := by
  letI : CommGroup (RelativeIdeleGroup F E) :=
    inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (RelativeIdeleGroup.principalSubgroup F E)

noncomputable instance
    rationalAbstractRelativeClassGroupMul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    Mul (RelativeIdeleGroup.ClassGroup F E) :=
  (rationalAbstractRelativeClassGroupCommGroup F E).toMul

noncomputable instance
    rationalAbstractRelativeClassGroupMulOneClass
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    MulOneClass (RelativeIdeleGroup.ClassGroup F E) :=
  (rationalAbstractRelativeClassGroupCommGroup F E).toMulOneClass

noncomputable local instance extensionAbstractFixedFieldFiniteDimensional
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
  LocalClassFieldTheory.abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K hfinite

noncomputable local instance extensionAbstractFixedFieldNumberField
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
  NumberField.of_module_finite ℚ _

noncomputable def rationalAbstractExtensionIdeleClassEquiv
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      LocalClassFieldTheory.abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V ≃+
      Additive (RelativeIdeleGroup.ClassGroup F E) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) K
  let E :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    LocalClassFieldTheory.abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    MulEquiv.toAdditive
      ((TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm.trans
          (towerRelativeIdeleClassBaseChangeMulEquiv
            ℚ F E))
  exact
    (((extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal).trans
        eFixed.symm).trans eRelative.symm).trans eTower

theorem rationalIdeleClassEquivFixed_relativeCosetAction_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K)
    (q :
      (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
        extensionSubgroup
          (RamificationTheory.closedFixingSubgroup
            ℚ (SeparableClosure ℚ)
            (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
          (RamificationTheory.closedFixingSubgroup
            ℚ (SeparableClosure ℚ) K)
          (LocalClassFieldTheory.fixingSubgroupLeBase
            ℚ (SeparableClosure ℚ) K)) :
    (relativeCosetAction rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) q :
      rationalIdeleClassRepresentation.V) =
    Additive.ofMul
      (rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classEmbedding
          (rationalBaseFixingCosetEquivNormalClosure K q) c)) := by
  let hKN :
      K ≤ (rationalNormalClosure K :
        IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure K
  refine Quotient.inductionOn' q ?_
  intro σ
  have hembedding :
      rationalBaseFixingCosetEquivNormalClosure K
          (QuotientGroup.mk σ) =
        (AlgEquiv.restrictNormalHom
            (rationalNormalClosure K) σ.1).toAlgHom.comp
          (IntermediateField.inclusion
            hKN) := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    change
      σ.1 (x : SeparableClosure ℚ) =
        (((AlgEquiv.restrictNormalHom
          (rationalNormalClosure K) σ.1)
            (IntermediateField.inclusion
              hKN x) :
            rationalNormalClosure K) :
          SeparableClosure ℚ)
    exact
      (AlgEquiv.restrictNormal_commutes σ.1
        (rationalNormalClosure K)
        (IntermediateField.inclusion
          hKN x)).symm
  rw [hembedding]
  change
    Additive.ofMul
        (σ.1 •
          rationalIntermediateIdeleClassToDirectLimit K
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c)) =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classEmbedding
            ((AlgEquiv.restrictNormalHom
                (rationalNormalClosure K) σ.1).toAlgHom.comp
              (IntermediateField.inclusion
                hKN)) c))
  rw [show
      rationalIntermediateIdeleClassToDirectLimit K
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K) c) =
        (⟦⟨rationalNormalClosure K,
          rationalIntermediateIdeleClassToNormalClosure K
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c)⟩⟧ :
          rationalIdeleClassDirectLimit)
    from rfl,
    DirectLimit.smul_def]
  apply congrArg Additive.ofMul
  apply congrArg
    (fun d :
        RelativeIdeleGroup.ClassGroup ℚ (rationalNormalClosure K) =>
      (⟦⟨rationalNormalClosure K, d⟩⟧ :
        rationalIdeleClassDirectLimit))
  change
    (AlgEquiv.restrictNormalHom
        (rationalNormalClosure K) σ.1) •
      RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion hKN)
        ((relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)).symm
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K) c)) =
      RelativeIdeleGroup.classEmbedding
        ((AlgEquiv.restrictNormalHom
            (rationalNormalClosure K) σ.1).toAlgHom.comp
          (IntermediateField.inclusion
            hKN)) c
  rw [(relativeIdeleClassBaseChangeMulEquiv
    (K := ℚ) (L := K)).symm_apply_apply]
  exact
    rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding
      hKN σ.1 c

theorem rationalIdeleClassEquivFixed_relativeNorm_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    (relativeNorm rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))).1 =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classInclusion
            ℚ (rationalNormalClosure K)
            (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c))) := by
  classical
  let : Algebra K (rationalNormalClosure K) :=
    (IntermediateField.inclusion
      (IntermediateField.le_normalClosure K)).toRingHom.toAlgebra
  let : IsScalarTower ℚ K (rationalNormalClosure K) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let Q :=
    (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ)
        (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
      extensionSubgroup
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
  let := Fintype.ofFinite Q
  let term : Q → Additive rationalIdeleClassDirectLimit :=
    fun q =>
      (relativeCosetAction rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) q :
        Additive rationalIdeleClassDirectLimit)
  have hterm (q : Q) :
      Additive.toMul (term q) =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classEmbedding
            (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
    have h :=
      congrArg Additive.toMul
        (rationalIdeleClassEquivFixed_relativeCosetAction_coe
          K c q)
    exact h.trans (toMul_ofMul _)
  apply Additive.toMul.injective
  change
    Additive.toMul (∑ q : Q, term q) =
      rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classInclusion
          ℚ (rationalNormalClosure K)
          (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c))
  rw [toMul_sum]
  calc
    ∏ q : Q,
        Additive.toMul (term q) =
        ∏ q : Q,
          rationalRelativeIdeleClassToDirectLimit
            (rationalNormalClosure K)
            (RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
      apply Finset.prod_congr rfl
      intro q _
      exact hterm q
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (∏ q : Q,
            RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
      let g :=
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
      let f := fun q : Q =>
        RelativeIdeleGroup.classEmbedding
          (rationalBaseFixingCosetEquivNormalClosure K q) c
      have hmap (s : Finset Q) :
          g (s.prod f) =
            s.prod (fun q => g (f q)) := by
        induction s using Finset.induction_on with
        | empty =>
            exact g.map_one
        | @insert q s hqs ih =>
            rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
              g.map_mul, ih]
      change
        (∏ q : Q, g (f q)) =
          g (∏ q : Q, f q)
      exact (hmap Finset.univ).symm
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (∏ f : K →ₐ[ℚ] rationalNormalClosure K,
            RelativeIdeleGroup.classEmbedding f c) := by
      apply congrArg
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K))
      exact
        Fintype.prod_equiv
          (rationalBaseFixingCosetEquivNormalClosure K)
          (fun q : Q =>
            RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c)
          (fun f : K →ₐ[ℚ] rationalNormalClosure K =>
            RelativeIdeleGroup.classEmbedding f c)
          (fun _ => rfl)
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classInclusion
            ℚ (rationalNormalClosure K)
            (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c)) := by
      apply congrArg
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K))
      have hnorm :
          RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c =
            RelativeIdeleGroup.classNorm ℚ K c := by
        refine QuotientGroup.induction_on c ?_
        intro a
        rfl
      calc
        (∏ f : K →ₐ[ℚ] rationalNormalClosure K,
            RelativeIdeleGroup.classEmbedding f c) =
            RelativeIdeleGroup.classInclusion
              ℚ (rationalNormalClosure K)
              (RelativeIdeleGroup.classNorm ℚ K c) :=
          (RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_embeddings
            c).symm
        _ =
            RelativeIdeleGroup.classInclusion
              ℚ (rationalNormalClosure K)
              (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c) := by
          rw [hnorm]

theorem
    rationalAbstractFixedFieldIdeleClassEquivFixed_normToBase_coe
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H (le_baseField H))]
    (c : RelativeIdeleGroup.ClassGroup ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H)) :
    (normToBase rationalIdeleClassRepresentation H
        (rationalAbstractFixedFieldIdeleClassEquivFixed H
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ)
              (L := LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H) c))) :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))).1 =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure
            (LocalClassFieldTheory.abstractFixedField
              ℚ (SeparableClosure ℚ) H))
          (RelativeIdeleGroup.classInclusion
            ℚ
            (rationalNormalClosure
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H))
            (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H) c))) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H hfinite
  let x :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) F) :=
    rationalIdeleClassEquivFixed F
      (Additive.ofMul
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  let x' :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H
      (Additive.ofMul
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  have hx : x.1 = x'.1 := by
    simpa only [x, x', F] using
      (rationalAbstractFixedFieldIdeleClassEquivFixed_coe H
        (Additive.ofMul
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))).symm
  have htransport :=
    LocalClassFieldTheory.relativeNorm_coe_eq_of_closedSubgroup_eq
      rationalIdeleClassRepresentation
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ)
        (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
      (baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ) F)
      H
      (LocalClassFieldTheory.fixingSubgroupLeBase
        ℚ (SeparableClosure ℚ) F)
      (le_baseField H)
      (LocalClassFieldTheory.closedFixingSubgroup_bot_eq_baseField
        ℚ (SeparableClosure ℚ))
      (LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
        ℚ (SeparableClosure ℚ) H)
      x x' hx
  exact htransport.symm.trans
    (rationalIdeleClassEquivFixed_relativeNorm_coe F c)

section AbstractFixedFieldOrdinaryNorm

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance rationalFiniteAbstractField_quotient_finite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (le_baseField H.field)) :=
  H.finite

theorem
    rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    rationalIdeleClassEquivBaseFixed.symm
        (normToBase rationalIdeleClassRepresentation H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field c)) =
      Additive.ofMul
        (OrdinaryIdeleClass.normToBase ℚ
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field)
          (Additive.toMul c)) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let d : RelativeIdeleGroup.ClassGroup ℚ F :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F)).symm (Additive.toMul c)
  have hc :
      relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) d =
        Additive.toMul c := by
    simpa only [d] using
      ((relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := F)).apply_symm_apply
        (Additive.toMul c))
  have hcoe :
      (normToBase rationalIdeleClassRepresentation H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field c) :
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))).1 =
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit
            (rationalNormalClosure F)
            (RelativeIdeleGroup.classInclusion ℚ
              (rationalNormalClosure F)
              (RelativeIdeleGroup.Cohomology.ideleClassNorm
                ℚ F d))) := by
    have h :=
      rationalAbstractFixedFieldIdeleClassEquivFixed_normToBase_coe
        H.field d
    have hcAdd :
        Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) d) =
          c := by
      simpa only [ofMul_toMul] using congrArg Additive.ofMul hc
    rw [hcAdd] at h
    exact h
  have hordinary :
      OrdinaryIdeleClass.normToBase ℚ F (Additive.toMul c) =
        RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ F d := by
    rw [← hc]
    exact
      ordinaryIdeleClassNorm_relativeIdeleClassBaseChange d
  have hbase :=
    rationalIdeleClassEquivBaseFixed_coe
      (rationalNormalClosure F)
      (OrdinaryIdeleClass.normToBase ℚ F (Additive.toMul c))
  have hcoe' := hcoe.trans
    (congrArg
      (fun x : IdeleClassGroup ℚ =>
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit
            (rationalNormalClosure F)
            (RelativeIdeleGroup.classInclusion ℚ
              (rationalNormalClosure F) x)))
      hordinary.symm)
  apply rationalIdeleClassEquivBaseFixed.injective
  calc
    rationalIdeleClassEquivBaseFixed
        (rationalIdeleClassEquivBaseFixed.symm
          (normToBase rationalIdeleClassRepresentation H.field
            (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c))) =
      normToBase rationalIdeleClassRepresentation H.field
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :=
      rationalIdeleClassEquivBaseFixed.apply_symm_apply _
    _ = rationalIdeleClassEquivBaseFixed
        (Additive.ofMul
          (OrdinaryIdeleClass.normToBase ℚ F (Additive.toMul c))) := by
      apply Subtype.ext
      exact hcoe'.trans hbase.symm

end AbstractFixedFieldOrdinaryNorm

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedReciprocity
section
noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable def unramifiedLocalReciprocityIsoToGaloisGroup
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    NormQuotient K L ≃* Gal(L / K) :=
  (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L).trans
    (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm

@[simp]
theorem unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    unramifiedLocalReciprocityIsoToGaloisGroup K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K)) =
      arithmeticFrobeniusOfUnramifiedValuation K L := by
  unfold unramifiedLocalReciprocityIsoToGaloisGroup
  change (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm
      (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K))) =
    arithmeticFrobeniusOfUnramifiedValuation K L
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk]
  rw [LocalClassFieldTheory.valuationModDegreeMulHom_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit]
  simp
  rw [← galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius K L]
  exact (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm_apply_apply _

theorem unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit_zpow
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (m : Int) :
    unramifiedLocalReciprocityIsoToGaloisGroup K L
        ((normClass K L (inverseIntegerRingUniformizerFieldUnit K)) ^ m) =
      (arithmeticFrobeniusOfUnramifiedValuation K L) ^ m := by
  rw [map_zpow,
    unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit]

theorem unramifiedLocalReciprocityIsoToGaloisGroup_normClass
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalReciprocityIsoToGaloisGroup K L (normClass K L x) =
      (arithmeticFrobeniusOfUnramifiedValuation K L) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  unfold unramifiedLocalReciprocityIsoToGaloisGroup
  change (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm
      (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
        (normClass K L x)) =
    (arithmeticFrobeniusOfUnramifiedValuation K L) ^
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk]
  rw [LocalClassFieldTheory.valuationModDegreeMulHom_apply]
  rw [← galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius_zpow K L
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x))]
  exact (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm_apply_apply _

noncomputable def unramifiedLocalReciprocityIso
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    NormQuotient K L ≃* Group.Abelianization (Gal(L / K)) :=
  (unramifiedLocalReciprocityIsoToGaloisGroup K L).trans
    (galoisGroupEquivAbelianizationOfUnramifiedValuation K L)

@[simp]
theorem unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    unramifiedLocalReciprocityIso K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K)) =
      Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  unfold unramifiedLocalReciprocityIso
  change galoisGroupEquivAbelianizationOfUnramifiedValuation K L
      (unramifiedLocalReciprocityIsoToGaloisGroup K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K))) =
    Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)
  rw [unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit]
  rfl

theorem unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit_zpow
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (m : Int) :
    unramifiedLocalReciprocityIso K L
        ((normClass K L (inverseIntegerRingUniformizerFieldUnit K)) ^ m) =
      (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^ m := by
  rw [map_zpow,
    unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit]

theorem unramifiedLocalReciprocityIso_normClass
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalReciprocityIso K L (normClass K L x) =
      (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  unfold unramifiedLocalReciprocityIso
  change galoisGroupEquivAbelianizationOfUnramifiedValuation K L
      (unramifiedLocalReciprocityIsoToGaloisGroup K L (normClass K L x)) =
    (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)
  rw [unramifiedLocalReciprocityIsoToGaloisGroup_normClass]
  rw [galoisGroupEquivAbelianizationOfUnramifiedValuation_apply]
  rw [map_zpow]

noncomputable def unramifiedLocalArtinMap
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    Kˣ →* Group.Abelianization (Gal(L / K)) :=
  (unramifiedLocalReciprocityIso K L).toMonoidHom.comp (normClass K L)

@[simp]
theorem unramifiedLocalArtinMap_apply
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalArtinMap K L x =
      unramifiedLocalReciprocityIso K L (normClass K L x) :=
  rfl

theorem unramifiedLocalArtinMap_eq_frobenius_zpow
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalArtinMap K L x =
      (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  rw [unramifiedLocalArtinMap_apply,
    unramifiedLocalReciprocityIso_normClass]

end LocalClassFieldTheory
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.ValuationKrasner
section
noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open ValuationTheory.DiscreteValuationField

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : DVF.{u, v} K} {target : DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

theorem valuationSubringAutOfUniqueExtension_eq_of_fixed_of_close
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base target)
    (σ : Gal(L/K)) (a b : target.valuationSubring)
    (hfix :
      valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ b = b)
    (hclose :
      valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a ≠ a →
        IsDiscreteValuationRing.addVal target.valuationSubring
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a) <
          IsDiscreteValuationRing.addVal target.valuationSubring
            (a - b)) :
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq σ a = a := by
  by_contra hne
  have hfirst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - b) =
        IsDiscreteValuationRing.addVal target.valuationSubring
          (a - b) := by
    calc
      IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - b) =
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ (a - b)) := by
              apply congrArg
                (IsDiscreteValuationRing.addVal
                  target.valuationSubring)
              rw [map_sub, hfix]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (a - b) :=
        addVal_valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq σ (a - b)
  have hsecond :
      IsDiscreteValuationRing.addVal target.valuationSubring (b - a) =
        IsDiscreteValuationRing.addVal target.valuationSubring (a - b) := by
    have hneg : b - a = -(a - b) := by ring
    rw [hneg,
      (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg]
  have hultra :=
    IsDiscreteValuationRing.addVal_add
      (R := target.valuationSubring)
      (a :=
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - b)
      (b := b - a)
  have hle :
      IsDiscreteValuationRing.addVal target.valuationSubring (a - b) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - a) := by
    have hsum :
        (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - b) +
            (b - a) =
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a := by
      ring
    simpa [hfirst, hsecond, hsum] using hultra
  exact (not_le_of_gt (hclose hne)) hle

end Higher
end RamificationTheory.HilbertRamification

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.ValuationRestriction
section
noncomputable section

universe u v w x y z

namespace RamificationTheory.HilbertRamification
namespace Higher

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} {M : Type y}
variable [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra K M] [Algebra L M]
variable [IsScalarTower K L M] [Normal K L]
variable {base : DVF.{u, v} K}
variable {middle : DVF.{w, x} L}
variable {target : DVF.{y, z} M}
variable [base.valuation.HasExtension middle.valuation]
variable [middle.valuation.HasExtension target.valuation]
variable [base.valuation.HasExtension target.valuation]

theorem
    valuationSubringAutOfUniqueExtension_integerMap_restrictNormal
    (hmiddle :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base middle)
    (htarget :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base target)
    (σ : Gal(M / K)) (a : middle.valuationSubring) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) htarget σ
          (integerMap middle target a) =
      integerMap middle target
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := middle) hmiddle
          (σ.restrictNormal L) a) := by
  apply Subtype.ext
  change
    σ (algebraMap L M (a : L)) =
      algebraMap L M ((σ.restrictNormal L) (a : L))
  exact (AlgEquiv.restrictNormal_commutes σ L (a : L)).symm

end Higher
end RamificationTheory.HilbertRamification

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitExtensionAction
section
noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

theorem rationalIdeleClassEquivFixed_action_coe
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    rationalIdeleClassRepresentation.ρ σ
        (rationalIdeleClassEquivFixed E
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) c))).1 =
      (rationalIdeleClassEquivFixed E
        (Additive.ofMul
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) (τ • c)))).1 := by
  change
    Additive.ofMul
        (σ • rationalIntermediateIdeleClassToDirectLimit E
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) c)) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit E
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) (τ • c)))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_conjugation
      E σ τ hστ c)

theorem rationalIdeleClassEquivFixed_ambientAlgEquiv
    {E F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (e : E ≃ₐ[ℚ] F)
    (hσe : ∀ x : E,
      ((e x : F) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : IdeleClassGroup E) :
    rationalIdeleClassRepresentation.ρ σ
        (rationalIdeleClassEquivFixed E
          (Additive.ofMul c)).1 =
      (rationalIdeleClassEquivFixed F
        (Additive.ofMul (ideleClassCongr e c))).1 := by
  change
    Additive.ofMul
        (σ • rationalIntermediateIdeleClassToDirectLimit E c) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit F
          (ideleClassCongr e c))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_ambientAlgEquiv
      σ e hσe c)

private theorem relativeIdeleClassBaseChangeAddEquiv_apply
    (E : Type) [Field E] [NumberField E]
    (c : Additive (RelativeIdeleGroup.ClassGroup ℚ E)) :
    (MulEquiv.toAdditive
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))) c =
      Additive.ofMul
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) (Additive.toMul c)) := by
  rfl

private theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_coe
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    [FiniteDimensional ℚ
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)]
    [NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    (c : Additive
      (IdeleClassGroup
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))) :
    (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
        K L hLK c).1 =
      (rationalIdeleClassEquivFixed
        ((abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ) c).1 := by
  rfl

private theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_baseChange_coe
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    [FiniteDimensional ℚ
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)]
    [NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    (c : Additive
      (RelativeIdeleGroup.ClassGroup ℚ
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))) :
    (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
      ((MulEquiv.toAdditive
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ)
          (L := abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) hLK))) c)).1 =
      (rationalIdeleClassEquivFixed
        ((abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)
        (Additive.ofMul
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ)
            (L := abstractRelativeFixedField
              ℚ (SeparableClosure ℚ) hLK)
            (Additive.toMul c)))).1 := by
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let eFixed :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
  let eRelative :=
    MulEquiv.toAdditive
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  calc
    (eFixed (eRelative c)).1 =
        (rationalIdeleClassEquivFixed
          (E.restrictScalars ℚ) (eRelative c)).1 :=
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_coe
        K L hLK (eRelative c)
    _ = (rationalIdeleClassEquivFixed
          (E.restrictScalars ℚ)
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) (Additive.toMul c)))).1 :=
      congrArg
        (fun d =>
          (rationalIdeleClassEquivFixed
            (E.restrictScalars ℚ) d).1)
        (relativeIdeleClassBaseChangeAddEquiv_apply E c)

private theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_action_baseChange_coe
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    [FiniteDimensional ℚ
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)]
    [NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ₀ :
      abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK ≃ₐ[ℚ]
        abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)
    (hστ : ∀ y : abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK,
      ((τ₀ y : abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK) : SeparableClosure ℚ) =
        σ (y : SeparableClosure ℚ))
    (c : Additive
      (RelativeIdeleGroup.ClassGroup ℚ
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))) :
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    let eFixed :=
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
        K L hLK
    let eRelative :=
      MulEquiv.toAdditive
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E))
    rationalIdeleClassRepresentation.ρ σ
        (eFixed (eRelative c)).1 =
      (eFixed
        (eRelative
          (Additive.ofMul
            (τ₀ • Additive.toMul c)))).1 := by
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let eFixed :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
  let eRelative :=
    MulEquiv.toAdditive
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let E₀ := E.restrictScalars ℚ
  let τQ : E₀ ≃ₐ[ℚ] E₀ := τ₀
  let cRelQ : RelativeIdeleGroup.ClassGroup ℚ E₀ :=
    Additive.toMul c
  let cQ : IdeleClassGroup E₀ :=
    relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E₀) cRelQ
  let cτRelQ : RelativeIdeleGroup.ClassGroup ℚ E₀ :=
    τQ • cRelQ
  let cτQ : IdeleClassGroup E₀ :=
    relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E₀) cτRelQ
  have hστQ : ∀ y : E₀,
      ((τQ y : E₀) : SeparableClosure ℚ) =
        σ (y : SeparableClosure ℚ) := by
    exact hστ
  have hAction :=
    rationalIdeleClassEquivFixed_ambientAlgEquiv
      (E := E₀) (F := E₀)
      σ τQ hστQ cQ
  have hLeft :
      (eFixed (eRelative c)).1 =
        (rationalIdeleClassEquivFixed
          E₀ (Additive.ofMul cQ)).1 := by
    exact
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_baseChange_coe
        K L hLK c
  have hCongr :
      ideleClassCongr τQ cQ = cτQ := by
    exact
      (relativeIdeleClassBaseChangeMulEquiv_smul_congr
        τQ cRelQ).symm
  have hcτRaw :
      cτQ =
        relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)
          (τ₀ • Additive.toMul c) := by
    rfl
  have hRight :
      (rationalIdeleClassEquivFixed
        E₀ (Additive.ofMul (ideleClassCongr τQ cQ))).1 =
        (eFixed
          (eRelative
            (Additive.ofMul
              (τ₀ • Additive.toMul c)))).1 := by
    calc
      _ = (rationalIdeleClassEquivFixed
            E₀ (Additive.ofMul cτQ)).1 :=
        congrArg
          (fun d =>
            (rationalIdeleClassEquivFixed
              E₀ (Additive.ofMul d)).1)
          hCongr
      _ = (rationalIdeleClassEquivFixed
            E₀
            (Additive.ofMul
              (relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := E)
                (τ₀ • Additive.toMul c)))).1 :=
        congrArg
          (fun d =>
            (rationalIdeleClassEquivFixed
              E₀ (Additive.ofMul d)).1)
          hcτRaw
      _ = _ :=
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_baseChange_coe
          K L hLK
          (Additive.ofMul
            (τ₀ • Additive.toMul c))).symm
  calc
    rationalIdeleClassRepresentation.ρ σ
        (eFixed (eRelative c)).1 =
        rationalIdeleClassRepresentation.ρ σ
          (rationalIdeleClassEquivFixed
            E₀ (Additive.ofMul cQ)).1 :=
      congrArg (rationalIdeleClassRepresentation.ρ σ) hLeft
    _ = (rationalIdeleClassEquivFixed
          E₀
          (Additive.ofMul
            (ideleClassCongr τQ cQ))).1 :=
      hAction
    _ = _ := hRight

private theorem
    rationalAbstractExtensionIdeleClassEquiv_action_fixed_mk
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (σ : K.toSubgroup)
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    let M :=
      extensionFixedRepresentation rationalIdeleClassRepresentation
        K L hLK hnormal
    let eAmbient :=
      extensionFixedRepresentationEquiv
        rationalIdeleClassRepresentation K L hLK hnormal
    let eFixed :=
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
    let eRelative :=
      MulEquiv.toAdditive
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E))
    let eQ :=
      abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ) K L hLK hnormal
    let τ : E ≃ₐ[F] E :=
      eQ (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)
    let τ₀ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
    let c : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
      eRelative.symm (eFixed.symm (eAmbient x))
    eAmbient
        (M.ρ
          (QuotientGroup.mk' (extensionSubgroup K L hLK) σ) x) =
      eFixed
        (eRelative
          (Additive.ofMul (τ₀ • Additive.toMul c))) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :=
    MulEquiv.toAdditive
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eQ :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let τ : E ≃ₐ[F] E :=
    eQ (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)
  let τ₀ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
  let c : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
    eRelative.symm (eFixed.symm (eAmbient x))
  have hc :
      eFixed (eRelative c) = eAmbient x := by
    calc
      eFixed (eRelative c) =
          eFixed (eFixed.symm (eAmbient x)) :=
        congrArg eFixed
          (eRelative.apply_symm_apply
            (eFixed.symm (eAmbient x)))
      _ = eAmbient x :=
        eFixed.apply_symm_apply (eAmbient x)
  have hστ : ∀ y : E,
      ((τ₀ y : E) : SeparableClosure ℚ) =
        σ.1 (y : SeparableClosure ℚ) := by
    intro y
    change
      ((τ y : E) : SeparableClosure ℚ) =
        σ.1 (y : SeparableClosure ℚ)
    simpa only [τ, eQ] using
      (abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
        ℚ (SeparableClosure ℚ) K L hLK hnormal σ y).symm
  apply Subtype.ext
  calc
    (eAmbient
        (M.ρ
          (QuotientGroup.mk' (extensionSubgroup K L hLK) σ) x)).1 =
        relativeCosetAction rationalIdeleClassRepresentation
          K L hLK (eAmbient x)
          (QuotientGroup.mk'
            (extensionSubgroup K L hLK) σ) :=
      extensionFixedRepresentation_action_coe
        rationalIdeleClassRepresentation K L hLK hnormal
          (QuotientGroup.mk'
            (extensionSubgroup K L hLK) σ) x
    _ =
        rationalIdeleClassRepresentation.ρ σ.1
          (eAmbient x).1 := by
      change
        relativeCosetAction rationalIdeleClassRepresentation
            K L hLK (eAmbient x) (QuotientGroup.mk σ) =
          rationalIdeleClassRepresentation.ρ σ.1
            (eAmbient x).1
      exact
        relativeCosetAction_mk
          rationalIdeleClassRepresentation K L hLK
          (eAmbient x) σ
    _ =
        rationalIdeleClassRepresentation.ρ σ.1
          (eFixed (eRelative c)).1 := by
      rw [hc]
    _ =
        (eFixed
          (eRelative
            (Additive.ofMul
              (τ₀ • Additive.toMul c)))).1 := by
      exact
        rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_action_baseChange_coe
          K L hLK σ.1 τ₀ hστ c

private theorem rationalTowerRelativeIdeleClassBaseChangeAddEquiv_smul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E]
    (τ : E ≃ₐ[F] E)
    (c : Additive (RelativeIdeleGroup.ClassGroup ℚ E)) :
    let eTower :
        Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
          Additive (RelativeIdeleGroup.ClassGroup F E) :=
      (MulEquiv.toAdditive
        (TowerRelativeIdeleGroup.classGroupEquiv
          ℚ F E).symm).trans
        (MulEquiv.toAdditive
          (towerRelativeIdeleClassBaseChangeMulEquiv
            ℚ F E))
    eTower
        (Additive.ofMul
          ((τ.restrictScalars ℚ) • Additive.toMul c)) =
      Additive.ofMul
        (τ • Additive.toMul (eTower c)) := by
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    (MulEquiv.toAdditive
      (TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm).trans
      (MulEquiv.toAdditive
        (towerRelativeIdeleClassBaseChangeMulEquiv
          ℚ F E))
  apply Additive.toMul.injective
  change
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
        ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm
          ((τ.restrictScalars ℚ) • Additive.toMul c)) =
      τ •
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
          ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm
            (Additive.toMul c))
  exact
    towerRelativeIdeleClassBaseChangeMulEquiv_smul
      ℚ F E τ (Additive.toMul c)

private theorem addEquiv_trans_symm_trans_symm_trans_apply_eq
    {V A B C D : Type*}
    [Add V] [Add A] [Add B] [Add C] [Add D]
    (eV : V ≃+ D) (eB : B ≃+ D)
    (eA : A ≃+ B) (eC : A ≃+ C)
    {y : V} {z : A} {w : C}
    (h : eV y = eB (eA z))
    (ht : eC z = w) :
    (((eV.trans eB.symm).trans eA.symm).trans eC) y = w := by
  change eC (eA.symm (eB.symm (eV y))) = w
  rw [h, eB.symm_apply_apply, eA.symm_apply_apply]
  exact ht

private theorem rationalAbstractExtensionIdeleClassEquiv_action_mk
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (σ : K.toSubgroup)
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L hLK hnormal
    letI : MulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E) :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
        ((extensionFixedRepresentation rationalIdeleClassRepresentation
          K L hLK hnormal).ρ
            (QuotientGroup.mk'
              (extensionSubgroup K L hLK) σ) x) =
      (Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E)).ρ
          (abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ) K L hLK hnormal
            (QuotientGroup.mk'
              (extensionSubgroup K L hLK) σ))
          (rationalAbstractExtensionIdeleClassEquiv
            K L hLK hnormal x) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let : MulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    (MulEquiv.toAdditive
      (TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm).trans
      (MulEquiv.toAdditive
        (towerRelativeIdeleClassBaseChangeMulEquiv
          ℚ F E))
  let eQ :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let τ : E ≃ₐ[F] E :=
    eQ (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)
  let τ₀ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
  let c : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
    eRelative.symm (eFixed.symm (eAmbient x))
  change
    (((eAmbient.trans eFixed.symm).trans eRelative.symm).trans eTower)
        (M.ρ
          (QuotientGroup.mk'
            (extensionSubgroup K L hLK) σ) x) =
      Additive.ofMul
        (τ • Additive.toMul
          (eTower
            (eRelative.symm
              (eFixed.symm (eAmbient x)))))
  apply addEquiv_trans_symm_trans_symm_trans_apply_eq
      eAmbient eFixed eRelative eTower
      (z := Additive.ofMul (τ₀ • Additive.toMul c))
  · exact
      rationalAbstractExtensionIdeleClassEquiv_action_fixed_mk
        K L hLK hnormal σ x
  · simpa only [eTower, τ₀, c] using
      (rationalTowerRelativeIdeleClassBaseChangeAddEquiv_smul
        F E τ c)

theorem rationalAbstractExtensionIdeleClassEquiv_action
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L hLK hnormal
    letI : MulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E) :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
        ((extensionFixedRepresentation rationalIdeleClassRepresentation
          K L hLK hnormal).ρ q x) =
      (Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E)).ρ
          (abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ) K L hLK hnormal q)
          (rationalAbstractExtensionIdeleClassEquiv
            K L hLK hnormal x) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let : MulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  refine Quotient.inductionOn' q ?_
  intro σ
  exact
    rationalAbstractExtensionIdeleClassEquiv_action_mk
      K L hLK hnormal σ x

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedNormalization
section
noncomputable section

namespace LocalClassFieldTheory

open scoped IsMulCommutative ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

private abbrev G (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

private abbrev A (K : Type) [Field K] : Rep ℤ (G K) :=
  intrinsicAbsoluteUnits K

private abbrev B (K : Type) [Field K] : ClosedSubgroup (G K) :=
  intrinsicAbstractBase K

private def extensionQuotientEquivOfEq
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK : K = K') (hL : L = L') :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K') := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  exact Equiv.refl _

section BasePrime

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem localHenselianValuation_valuationAt_baseUnit
    (x : Kˣ) :
    (((localHenselianValuation K).valuationAt (intrinsicFiniteAbstractBase K)
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
        (Additive.ofMul x)) :
        (localHenselianValuation K).valueGroup) : ZHat) =
      Int.castRingHom ZHat
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x)) := by
  let : Finite ((baseField (G K)).toSubgroup ⧸
      extensionSubgroup (baseField (G K)) (B K) (le_baseField (B K))) :=
    (intrinsicFiniteAbstractBase K).finite
  have h :=
    (localHenselianValuation K).residueDegree_nsmul_dividedAt
      (intrinsicFiniteAbstractBase K)
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
        (Additive.ofMul x))
  rw [intrinsicFiniteAbstractBase_residueDegree_eq_one K, one_nsmul] at h
  rw [(localHenselianValuation K).valuationAt_coe, h]
  change localBaseValuation K
      (normToBase (A K) (B K)
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x))) =
    Int.castRingHom ZHat
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul x))
  let a : ambientFixedAddSubgroup (A K) (baseField (G K)) :=
    baseFieldUnitsEquiv K (Additive.ofMul x)
  have ha :
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x) =
        fixedFieldInclusion (A K) (baseField (G K)) (B K)
          (le_baseField (B K)) a := by
    apply Subtype.ext
    rfl
  rw [ha]
  let E : DegreeData.FiniteAbstractExtension (G K) := {
    field := B K
    base := baseField (G K)
    below := le_baseField (B K)
    finiteQuotient := inferInstance }
  change localBaseValuation K
      (relativeNorm (A K) (baseField (G K)) (B K)
        (le_baseField (B K))
        (fixedFieldInclusion (A K) (baseField (G K)) (B K)
          (le_baseField (B K)) a)) = _
  rw [relativeNorm_fixedFieldInclusion (A K) E]
  have hdegree :
      (E.degree : ℕ) = 1 := by
    rw [← E.relIndex_eq_degree]
    change (B K).toSubgroup.relIndex (baseField (G K)).toSubgroup = 1
    rw [show B K = baseField (G K) from
      closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K)]
    exact Subgroup.relIndex_self (H := (baseField (G K)).toSubgroup)
  rw [hdegree, one_nsmul]
  exact localBaseValuation_baseFieldUnitsEquiv K (Additive.ofMul x)

noncomputable def localAbstractPrimeFieldUnit : Kˣ :=
  Additive.toMul
    ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
      ((localHenselianValuation K).chosenPrimeElement
        (intrinsicFiniteAbstractBase K)))

theorem valuationMap_localAbstractPrimeFieldUnit_mod
    (n : ℕ) (hn : 0 < n) :
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (localAbstractPrimeFieldUnit K)) : ZMod n) = 1 := by
  let v := localHenselianValuation K
  let pi : ambientFixedAddSubgroup (A K) (B K) :=
    v.chosenPrimeElement (intrinsicFiniteAbstractBase K)
  have htransport :
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul (localAbstractPrimeFieldUnit K)) =
        pi := by
    change
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          ((baseUnitsEquivGaloisAmbientFixed K
            (SeparableClosure K)).symm pi) = pi
    exact
      (baseUnitsEquivGaloisAmbientFixed K
        (SeparableClosure K)).apply_symm_apply pi
  have hvalue :=
    localHenselianValuation_valuationAt_baseUnit K
      (localAbstractPrimeFieldUnit K)
  rw [htransport, v.valuationAt_chosenPrimeElement] at hvalue
  have hvalue := hvalue.symm
  change Int.castRingHom ZHat
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (localAbstractPrimeFieldUnit K))) = 1 at hvalue
  have hred := congrArg (zHatReduction n hn) hvalue
  simpa only [zHatReduction_int, zHatReduction_one] using hred

end BasePrime

section UnramifiedPrimeClass

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]

private noncomputable instance normalizationIntegerRingIsIntegralClosure :
    IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  localCompleteDVF_integerRing_isIntegralClosure K L

variable
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

omit [IsUniformAddGroup L] in

theorem normClass_localAbstractPrimeFieldUnit_eq_uniformizer :
    normClass K L (localAbstractPrimeFieldUnit K) =
      normClass K L
        (inverseIntegerRingUniformizerFieldUnit K) := by
  apply
    (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L).injective
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk,
    normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk,
    valuationModDegreeMulHom_apply,
    valuationModDegreeMulHom_apply,
    valuationMap_localAbstractPrimeFieldUnit_mod K
      (Module.finrank K L) (Module.finrank_pos),
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit]
  simp

omit [IsUniformAddGroup L] in

theorem localArtinMonoidHom_localAbstractPrimeFieldUnit :
    localArtinMonoidHom K L (localAbstractPrimeFieldUnit K) =
      Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  let i := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  let D := localResidueDatum K
  let v := localHenselianValuation K
  let hcf := separableClosureUnits_isClassFormation K
  let E := finiteGaloisAbstractExtensionOfEmbedding K L i
  let Kbase := intrinsicFiniteAbstractBase K
  let KR := Kbase.toFiniteResidueAbstractField D
  letI : (extensionSubgroup (B K) E.field E.below).Normal := E.normal
  letI : (extensionSubgroup Kbase.field E.field E.below).Normal := E.normal
  letI : (extensionSubgroup KR.field E.field E.below).Normal := E.normal
  let hEfinite : Finite ((B K).toSubgroup ⧸
      extensionSubgroup (B K) E.field E.below) := E.finite
  let hKbaseEfinite : Finite (Kbase.field.toSubgroup ⧸
      extensionSubgroup Kbase.field E.field E.below) := E.finite
  let hKREfinite : Finite (KR.field.toSubgroup ⧸
      extensionSubgroup KR.field E.field E.below) := E.finite
  let sigma := D.chosenUnramifiedFrobeniusLift KR E.field E.below
  let q := D.unramifiedFrobenius KR E.field E.below
  have hUnramified : E.IsUnramified D := by
    simpa only [D, E, B] using
      finiteGaloisAbstractExtensionOfEmbedding_isUnramified K L i
  let S := D.frobeniusFixedField KR E.field E.below sigma
  let hSB := D.frobeniusFixedField_le
    KR E.field E.below sigma
  let hSBfinite :
      Finite ((B K).toSubgroup ⧸
        extensionSubgroup (B K) S hSB) :=
    D.frobeniusFixedField_finite
      KR E.field E.below sigma
  let hSabsoluteFinite :
      Finite ((baseField (G K)).toSubgroup ⧸
        extensionSubgroup (baseField (G K)) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite
      Kbase E.field E.below sigma
  let Sfinite : FiniteAbstractField (G K) := ⟨S, hSabsoluteFinite⟩
  let pi : ambientFixedAddSubgroup (A K) S :=
    fixedFieldInclusion (A K) (B K) S hSB
      (v.chosenPrimeElement Kbase)
  have hpi : v.IsPrimeElement Sfinite pi := by
    simpa only [Kbase, KR, sigma, S, hSB, Sfinite, pi] using
      v.unramifiedFrobenius_includedPrime_isPrime
        Kbase E.field E.below hUnramified
  have hnorm :
      relativeNorm (A K) (B K) S hSB pi =
        v.chosenPrimeElement Kbase := by
    simpa only [Kbase, KR, sigma, S, hSB, pi] using
      v.unramifiedFrobenius_primeNorm
        Kbase E.field E.below hUnramified
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let xNorm : Kˣ :=
    Additive.toMul
      (e.symm (relativeNorm (A K) (B K) S hSB pi))
  have hxNorm :
      e (Additive.ofMul xNorm) =
        relativeNorm (A K) (B K) S hSB pi := by
    exact e.apply_symm_apply _
  have hsymbol :=
    concreteNormResidueSymbolOfEmbedding_apply_primeNorm
      K L i D v hcf q sigma (by rfl) pi hpi xNorm hxNorm
  dsimp only [xNorm] at hsymbol
  have hx :
      Additive.toMul
          (e.symm (relativeNorm (A K) (B K) S hSB pi)) =
        localAbstractPrimeFieldUnit K := by
    rw [hnorm]
    rfl
  change
    concreteNormResidueSymbolOfEmbedding K L i D v hcf
        (Additive.toMul
          (e.symm (relativeNorm (A K) (B K) S hSB pi))) =
      Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q)
    at hsymbol
  rw [hx, ← localArtinMonoidHom_eq_of_embedding K L i] at hsymbol
  have hq :
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q =
        arithmeticFrobeniusOfUnramifiedValuation K L := by
    rw [←
      finiteGaloisAbstractUnramifiedFrobenius_eq_arithmeticFrobenius
        K L i]
    rfl
  rw [hq] at hsymbol
  exact hsymbol

theorem abelianizationEquivNormQuotient_symm_eq_unramifiedLocalReciprocityIso :
    (abelianizationEquivNormQuotient K L).symm =
      unramifiedLocalReciprocityIso K L := by
  let p : NormQuotient K L :=
    normClass K L (localAbstractPrimeFieldUnit K)
  let e :=
    normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
  have hep :
      e p =
        Multiplicative.ofAdd
          (1 : ZMod (Module.finrank K L)) := by
    change e
      (normClass K L (localAbstractPrimeFieldUnit K)) = _
    rw [normClass_localAbstractPrimeFieldUnit_eq_uniformizer
      K L]
    rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk,
      valuationModDegreeMulHom_apply,
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
      v_inverseIntegerRingUniformizerFieldUnit]
    simp
  have hpowers (z : NormQuotient K L) :
      ∃ m : ℤ, p ^ m = z := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e z).toAdd
    refine ⟨m, ?_⟩
    apply e.injective
    rw [map_zpow, hep]
    rw [← ofAdd_zsmul]
    apply Multiplicative.ext
    simpa [zsmul_eq_mul] using hm
  have hcanonical :
      (abelianizationEquivNormQuotient K L).symm p =
        Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L) := by
    change localArtinMonoidHom K L (localAbstractPrimeFieldUnit K) = _
    exact localArtinMonoidHom_localAbstractPrimeFieldUnit K L
  have hactual :
      unramifiedLocalReciprocityIso K L p =
        Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L) := by
    change unramifiedLocalReciprocityIso K L
      (normClass K L (localAbstractPrimeFieldUnit K)) =
        _
    rw [normClass_localAbstractPrimeFieldUnit_eq_uniformizer
      K L]
    exact
      unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit
        K L
  apply MulEquiv.ext
  intro z
  obtain ⟨m, rfl⟩ := hpowers z
  rw [map_zpow, map_zpow, hcanonical, hactual]

theorem localArtinMonoidHom_eq_unramifiedLocalArtinMap :
    localArtinMonoidHom K L =
      unramifiedLocalArtinMap K L := by
  apply MonoidHom.ext
  intro x
  change
    (abelianizationEquivNormQuotient K L).symm (normClass K L x) =
      unramifiedLocalReciprocityIso K L
        (normClass K L x)
  rw [abelianizationEquivNormQuotient_symm_eq_unramifiedLocalReciprocityIso K L]

@[simp]
theorem localArtinMonoidHom_inverseIntegerRingUniformizerFieldUnit :
    localArtinMonoidHom K L
        (inverseIntegerRingUniformizerFieldUnit K) =
      Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  rw [localArtinMonoidHom_eq_unramifiedLocalArtinMap K L]
  change
    unramifiedLocalReciprocityIso K L
        (normClass K L
          (inverseIntegerRingUniformizerFieldUnit K)) =
      Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L)
  exact
    unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit
      K L

theorem localArtinMonoidHom_eq_frobenius_zpow (x : Kˣ) :
    localArtinMonoidHom K L x =
      (Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul x) := by
  rw [localArtinMonoidHom_eq_unramifiedLocalArtinMap K L]
  exact unramifiedLocalArtinMap_eq_frobenius_zpow K L x

theorem localArtinMap_eq_frobenius_zpow (x : Kˣ) :
    localArtinMap K L x =
      (topologicalAbelianization_finite_equiv K L
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L))) ^
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
              (Additive.ofMul x) := by
  apply (topologicalAbelianization_finite_equiv K L).symm.injective
  rw [map_zpow,
    (topologicalAbelianization_finite_equiv K L).symm_apply_apply]
  change
    (((topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
      (localArtinMap K L).toMonoidHom) x) =
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
              (Additive.ofMul x)
  rw [localArtinMap_toMonoidHom,
    localArtinMonoidHom_eq_frobenius_zpow]

omit [IsUniformAddGroup L] in

@[simp]
theorem localArtinMap_localAbstractPrimeFieldUnit :
    localArtinMap K L (localAbstractPrimeFieldUnit K) =
      topologicalAbelianization_finite_equiv K L
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)) := by
  apply (topologicalAbelianization_finite_equiv K L).symm.injective
  rw [(topologicalAbelianization_finite_equiv K L).symm_apply_apply]
  change
    (((topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
      (localArtinMap K L).toMonoidHom) (localAbstractPrimeFieldUnit K)) =
        Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)
  rw [localArtinMap_toMonoidHom]
  exact localArtinMonoidHom_localAbstractPrimeFieldUnit K L

@[simp]
theorem localArtinMap_uniformizer :
    localArtinMap K L (inverseIntegerRingUniformizerFieldUnit K) =
      topologicalAbelianization_finite_equiv K L
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)) := by
  rw [localArtinMap_eq_frobenius_zpow,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit, zpow_one]

theorem localArtinMap_eq_one_of_valuationMap_eq_zero
    (x : Kˣ)
    (hx : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul x) = 0) :
    localArtinMap K L x = 1 := by
  rw [localArtinMap_eq_frobenius_zpow, hx, zpow_zero]

@[simp]
theorem localArtinMap_units_unramified (u : 𝒪[K]ˣ) :
    localArtinMap K L (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u) = 1 := by
  apply localArtinMap_eq_one_of_valuationMap_eq_zero K L
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits]

end UnramifiedPrimeClass

section AbelianUnramifiedPrimeClass

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

theorem abelianLocalArtinMonoidHom_eq_frobenius_zpow (x : Kˣ) :
    abelianLocalArtinMonoidHom K L x =
      (arithmeticFrobeniusOfUnramifiedValuation K L) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x) := by
  simp only [abelianLocalArtinMonoidHom, MonoidHom.coe_comp,
    Function.comp_apply]
  rw [localArtinMonoidHom_eq_frobenius_zpow K L x, map_zpow]
  exact
    congrArg
      (fun σ : Gal(L / K) =>
        σ ^ LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x))
      ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm_apply_apply
        (arithmeticFrobeniusOfUnramifiedValuation K L))

end AbelianUnramifiedPrimeClass

end LocalClassFieldTheory

namespace ClassFieldTheory

open scoped ValuativeRel

theorem finiteAbelianLocalArtinMap_eq_frobenius_zpow
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : Kˣ) :
    LocalClassFieldTheory.abelianLocalArtinMap K L x =
      (LocalFieldTheory.arithmeticFrobeniusOfUnramifiedValuation K L) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x) := by
  calc
    LocalClassFieldTheory.abelianLocalArtinMap K L x =
        LocalClassFieldTheory.abelianLocalArtinMonoidHom K L x :=
      DFunLike.congr_fun
        (LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K L) x
    _ = _ :=
      LocalClassFieldTheory.abelianLocalArtinMonoidHom_eq_frobenius_zpow K L x

theorem finiteAbelianLocalArtinMap_uniformizer
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (π : Kˣ)
    (hπ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul π) = 1) :
    LocalClassFieldTheory.abelianLocalArtinMap K L π =
      LocalFieldTheory.arithmeticFrobeniusOfUnramifiedValuation K L := by
  rw [finiteAbelianLocalArtinMap_eq_frobenius_zpow K L π, hπ, zpow_one]

theorem finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (π : Kˣ)
    (hπ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul π) = 1)
    (x : 𝒪[L]) :
    ∃ z : 𝒪[L],
      (z : L) = (LocalClassFieldTheory.abelianLocalArtinMap K L π) (x : L) ∧
        IsLocalRing.residue 𝒪[L] z =
          (IsLocalRing.residue 𝒪[L] x) ^ Nat.card 𝓀[K] := by
  let σ : Gal(L / K) := LocalClassFieldTheory.abelianLocalArtinMap K L π
  let z : 𝒪[L] :=
    LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x
  refine ⟨z, ?_, ?_⟩
  · exact
      LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure_apply
        K L σ x
  · have hres :=
      (LocalFieldTheory.galoisGroupResidueFieldEquivOfIsIntegralClosure_residue
        K L σ x).symm
    change
      IsLocalRing.residue 𝒪[L] z =
        LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ
          (IsLocalRing.residue 𝒪[L] x) at hres
    rw [show σ =
      LocalFieldTheory.arithmeticFrobeniusOfUnramifiedValuation K L from
        finiteAbelianLocalArtinMap_uniformizer K L π hπ] at hres
    exact hres.trans
      (LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
        K L (IsLocalRing.residue 𝒪[L] x))

end ClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.FiniteNormArithmetic
section
open scoped BigOperators NNReal NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations
open Function

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

private theorem finprod_over_fibers
    {α β G : Type*} [CommMonoid G]
    (g : α → β) (f : α → G)
    (hf : HasFiniteMulSupport f) :
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
      ∏ᶠ x : α, f x := by
  classical
  let s := hf.toFinset
  have hFiber (b : β) :
      (∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ x ∈ s with g x = b, f x := by
    rw [finprod_eq_prod_of_mulSupport_subset
      (fun x : {x : α // g x = b} => f x.1)
      (s := s.subtype fun x => g x = b)]
    · simp only [Finset.prod_subtype_eq_prod_filter]
    · intro x hx
      change x ∈ s.subtype (fun x => g x = b)
      change f x.1 ≠ 1 at hx
      exact Finset.mem_subtype.mpr (hf.mem_toFinset.2 hx)
  calc
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ᶠ b : β,
          ∏ x ∈ s with g x = b, f x :=
      finprod_congr hFiber
    _ = ∏ x ∈ s, f x := by
      rw [finprod_eq_prod_of_mulSupport_subset _
        (s.mulSupport_of_fiberwise_prod_subset_image f g)]
      exact
        Finset.prod_fiberwise_of_maps_to
          (t := s.image g)
          (fun x hx => Finset.mem_image_of_mem g hx) f
    _ = ∏ᶠ x : α, f x :=
      (finprod_eq_prod f hf).symm

private theorem finiteAbsoluteNorm_eq_finprod
    (a : FiniteIdeleGroup K) :
    FiniteIdeleGroup.absoluteNorm a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        FiniteIdeleGroup.primeNorm v ^
          (FiniteIdeleGroup.localOrder v (a v)).toAdd := by
  classical
  let e := (FiniteIdeleGroup.valuationVector a).toAdd
  have heval (v : HeightOneSpectrum (𝓞 K)) :
      e v =
        (FiniteIdeleGroup.localOrder v (a v)).toAdd := by
    simpa only [e] using
      FiniteIdeleGroup.valuationVector_apply a v
  have hsupport :
      mulSupport
          (fun v : HeightOneSpectrum (𝓞 K) =>
            FiniteIdeleGroup.primeNorm v ^ e v) ⊆
        e.support := by
    intro v hv
    by_contra hmem
    have hev : e v = 0 :=
      Finsupp.notMem_support_iff.mp hmem
    exact hv (by simp [hev])
  rw [FiniteIdeleGroup.absoluteNorm_apply]
  change
    e.prod
        (fun v n => FiniteIdeleGroup.primeNorm v ^ n) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        FiniteIdeleGroup.primeNorm v ^
          (FiniteIdeleGroup.localOrder v (a v)).toAdd
  calc
    e.prod
          (fun v n => FiniteIdeleGroup.primeNorm v ^ n) =
        ∏ v ∈ e.support,
          FiniteIdeleGroup.primeNorm v ^ e v := rfl
    _ =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          FiniteIdeleGroup.primeNorm v ^ e v :=
      (finprod_eq_prod_of_mulSupport_subset _ hsupport).symm
    _ =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          FiniteIdeleGroup.primeNorm v ^
            (FiniteIdeleGroup.localOrder v (a v)).toAdd :=
      finprod_congr fun v => by rw [heval]

omit [FiniteDimensional K L] in

theorem primeNorm_above
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀}) :
    FiniteIdeleGroup.primeNorm W.1 =
      FiniteIdeleGroup.primeNorm v₀ ^
        W.1.asIdeal.inertiaDeg (𝓞 K) := by
  let : W.1.asIdeal.LiesOver v₀.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  apply Units.ext
  apply NNReal.eq
  change
    (Ideal.absNorm W.1.asIdeal : ℝ) =
      (Ideal.absNorm v₀.asIdeal : ℝ) ^
        W.1.asIdeal.inertiaDeg (𝓞 K)
  exact_mod_cast
    (Ideal.absNorm_pow_inertiaDeg
      v₀.asIdeal W.1.asIdeal).symm

private theorem zpow_finset_sum
    {G : Type*} [CommGroup G]
    {ι : Type*} (g : G) (s : Finset ι) (e : ι → ℤ) :
    g ^ (∑ i ∈ s, e i) =
      ∏ i ∈ s, g ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp [hi, ih, zpow_add]

theorem finiteComponentOrder_norm
    (v₀ : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    letI : Fintype {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    letI : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K L v₀ W).toAlgebra
    (FiniteIdeleGroup.localOrder v₀
      (finiteComponent v₀ (norm K L a))).toAdd =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v₀},
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          (FiniteIdeleGroup.localOrder W.1
            (finiteComponent W.1 a)).toAdd := by
  classical
  dsimp only
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v₀
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀},
      Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K L v₀ W).toAlgebra
  have hcomponent :
      finiteComponent v₀ (norm K L a) =
        ∏ W : {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := K) W = v₀},
          LocalFieldTheory.normUnits
            (v₀.adicCompletion K) (W.1.adicCompletion L)
            (finiteComponent W.1 a) := by
    simpa only using
      finiteComponent_norm_eq_prod (K := K) (L := L) v₀ a
  rw [hcomponent]
  rw [map_prod]
  change
    (∑ W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀},
      (FiniteIdeleGroup.localOrder v₀
        (LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a))).toAdd) =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v₀},
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          (FiniteIdeleGroup.localOrder W.1
            (finiteComponent W.1 a)).toAdd
  apply Finset.sum_congr rfl
  intro W _
  exact
    FiniteIdeleGroup.localOrder_normUnits
      K L v₀ W (finiteComponent W.1 a)

theorem finiteAbsoluteNorm_norm
    (a : IdeleGroup L) :
    FiniteIdeleGroup.absoluteNorm (norm K L a).2 =
      FiniteIdeleGroup.absoluteNorm a.2 := by
  classical
  rw [finiteAbsoluteNorm_eq_finprod
      (K := K) ((norm K L a).2),
    finiteAbsoluteNorm_eq_finprod
      (K := L) a.2]
  have hfinite :
      HasFiniteMulSupport
        (fun W : HeightOneSpectrum (𝓞 L) =>
          FiniteIdeleGroup.primeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd) := by
    refine
      ((FiniteIdeleGroup.valuationVector a.2).toAdd.support.finite_toSet).subset
        ?_
    intro W hW
    by_contra hmem
    have hzero :
      (FiniteIdeleGroup.localOrder W
          (finiteComponent W a)).toAdd = 0 := by
      change (FiniteIdeleGroup.valuationVector a.2).toAdd W = 0
      exact Finsupp.notMem_support_iff.mp hmem
    apply hW
    change FiniteIdeleGroup.primeNorm W ^
      (FiniteIdeleGroup.localOrder W (finiteComponent W a)).toAdd = 1
    rw [hzero, zpow_zero]
  calc
    (∏ᶠ v₀ : HeightOneSpectrum (𝓞 K),
        FiniteIdeleGroup.primeNorm v₀ ^
          (FiniteIdeleGroup.localOrder v₀
            (finiteComponent v₀ (norm K L a))).toAdd) =
        ∏ᶠ v₀ : HeightOneSpectrum (𝓞 K),
          ∏ᶠ W : {W : HeightOneSpectrum (𝓞 L) //
              finitePlaceBelow (K := K) W = v₀},
            FiniteIdeleGroup.primeNorm W.1 ^
              (FiniteIdeleGroup.localOrder W.1
                (finiteComponent W.1 a)).toAdd := by
      apply finprod_congr
      intro v₀
      let vK := HeightOneSpectrum.adicAbv K v₀
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v₀
      let :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := L) vK hvK
      let eAbove :=
        finitePlaceExtensionEquivAbove
          (K := K) (L := L) v₀
      let : Fintype {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v₀} :=
        Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
      let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v₀},
          Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
        fun W =>
          (finitePlaceAdicCompletionMap
            K L v₀ W).toAlgebra
      calc
        FiniteIdeleGroup.primeNorm v₀ ^
              (FiniteIdeleGroup.localOrder v₀
                (finiteComponent v₀ (norm K L a))).toAdd =
            FiniteIdeleGroup.primeNorm v₀ ^
              (∑ W : {W : HeightOneSpectrum (𝓞 L) //
                    finitePlaceBelow (K := K) W = v₀},
                (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.1
                    (finiteComponent W.1 a)).toAdd) := by
          rw [finiteComponentOrder_norm K L v₀ a]
        _ =
            ∏ W : {W : HeightOneSpectrum (𝓞 L) //
                finitePlaceBelow (K := K) W = v₀},
              FiniteIdeleGroup.primeNorm v₀ ^
                ((W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.1
                    (finiteComponent W.1 a)).toAdd) := by
          simpa using
            zpow_finset_sum
              (FiniteIdeleGroup.primeNorm v₀)
              Finset.univ
              (fun W : {W : HeightOneSpectrum (𝓞 L) //
                  finitePlaceBelow (K := K) W = v₀} =>
                (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.1
                    (finiteComponent W.1 a)).toAdd)
        _ =
            ∏ W : {W : HeightOneSpectrum (𝓞 L) //
                finitePlaceBelow (K := K) W = v₀},
              FiniteIdeleGroup.primeNorm W.1 ^
                (FiniteIdeleGroup.localOrder W.1
                  (finiteComponent W.1 a)).toAdd := by
          apply Finset.prod_congr rfl
          intro W _
          rw [zpow_mul, zpow_natCast,
            ← primeNorm_above (K := K) (L := L) v₀ W]
        _ =
            ∏ᶠ W : {W : HeightOneSpectrum (𝓞 L) //
                finitePlaceBelow (K := K) W = v₀},
              FiniteIdeleGroup.primeNorm W.1 ^
                (FiniteIdeleGroup.localOrder W.1
                  (finiteComponent W.1 a)).toAdd :=
          (finprod_eq_prod_of_fintype _).symm
    _ =
        ∏ᶠ W : HeightOneSpectrum (𝓞 L),
          FiniteIdeleGroup.primeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd :=
      finprod_over_fibers
        (finitePlaceBelow (K := K))
        (fun W : HeightOneSpectrum (𝓞 L) =>
          FiniteIdeleGroup.primeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd)
        hfinite

omit [FiniteDimensional K L] in

theorem fractionalIdealAbsoluteNorm_extension_prime
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    FractionalIdealGroup.absoluteNorm
        (FractionalIdealGroup.extension K L
          (FractionalIdealGroup.prime v₀)) =
      FractionalIdealGroup.absoluteNorm
          (FractionalIdealGroup.prime v₀) ^
        Module.finrank K L := by
  let : Algebra
      (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.liftAlgebra _ _
  have hfinrank :
      Module.finrank
          (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) =
        Module.finrank K L := by
    exact
      Algebra.finrank_eq_of_equiv_equiv
        (FractionRing.algEquiv (𝓞 K) K).toRingEquiv
        (FractionRing.algEquiv (𝓞 L) L).toRingEquiv
        (by
          ext x
          exact IsFractionRing.algEquiv_commutes
            (FractionRing.algEquiv (𝓞 K) K)
            (FractionRing.algEquiv (𝓞 L) L) x)
  have hIdeal :
      Ideal.absNorm
          (v₀.asIdeal.map
            (algebraMap (𝓞 K) (𝓞 L))) =
        Ideal.absNorm v₀.asIdeal ^ Module.finrank K L := by
    simpa only [
      ← IsFractionRing.finrank_eq
        (𝓞 K) (FractionRing (𝓞 K))
        (𝓞 L) (FractionRing (𝓞 L)),
      hfinrank] using
      (Ideal.absNorm_algebraMap
        (𝓞 K) (𝓞 L) v₀.asIdeal)
  have hFractional :
      FractionalIdeal.absNorm
          ((FractionalIdealGroup.extension K L
              (FractionalIdealGroup.prime v₀) :
                FractionalIdealGroup L) :
            FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
        FractionalIdeal.absNorm
            ((FractionalIdealGroup.prime v₀ :
                FractionalIdealGroup K) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
          Module.finrank K L := by
    have hprime :
        ((FractionalIdealGroup.prime v₀ : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (v₀.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := rfl
    rw [FractionalIdealGroup.extension_prime_val,
      FractionalIdeal.coeIdeal_absNorm, hprime,
      FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast hIdeal
  apply Units.ext
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
        ((FractionalIdealGroup.extension K L
            (FractionalIdealGroup.prime v₀) :
              FractionalIdealGroup L) :
          FractionalIdeal (nonZeroDivisors (𝓞 L)) L) : ℚ) : ℝ) =
      ((FractionalIdeal.absNorm
          ((FractionalIdealGroup.prime v₀ :
              FractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) ^
        Module.finrank K L
  exact_mod_cast hFractional

omit [FiniteDimensional K L] in

private theorem fractionalIdealAbsoluteNorm_extension
    (I : FractionalIdealGroup K) :
    FractionalIdealGroup.absoluteNorm
        (FractionalIdealGroup.extension K L I) =
      FractionalIdealGroup.absoluteNorm I ^
        Module.finrank K L := by
  let left :
      FractionalIdealGroup K →* ℝ≥0ˣ :=
    (FractionalIdealGroup.absoluteNorm (K := L)).comp
      (FractionalIdealGroup.extension K L)
  let right :
      FractionalIdealGroup K →* ℝ≥0ˣ :=
    (powMonoidHom (Module.finrank K L) :
      ℝ≥0ˣ →* ℝ≥0ˣ).comp
        (FractionalIdealGroup.absoluteNorm (K := K))
  have hprime (v₀ : HeightOneSpectrum (𝓞 K)) :
      left (FractionalIdealGroup.prime v₀) =
        right (FractionalIdealGroup.prime v₀) := by
    simpa only [left, right, MonoidHom.comp_apply,
      powMonoidHom_apply] using
      fractionalIdealAbsoluteNorm_extension_prime
        (K := K) (L := L) v₀
  obtain ⟨e, rfl⟩ :=
    FractionalIdealGroup.factorization_surjective
      (K := K) I
  change
    left (FractionalIdealGroup.factorization e) =
      right (FractionalIdealGroup.factorization e)
  rw [FractionalIdealGroup.factorization,
    MonoidHom.mk'_apply, map_finsuppProd,
    map_finsuppProd]
  apply Finsupp.prod_congr
  intro v₀ _
  simpa only [FractionalIdealGroup.primePowerHom,
    MonoidHom.mk'_apply, toAdd_ofAdd, map_zpow] using
    congrArg
      (fun z : ℝ≥0ˣ => z ^ e.toAdd v₀)
      (hprime v₀)

theorem finiteAbsoluteNorm_extension
    (a : IdeleGroup K) :
    FiniteIdeleGroup.absoluteNorm
        (extension K L a).2 =
      FiniteIdeleGroup.absoluteNorm a.2 ^
        Module.finrank K L := by
  rw [FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm,
    show FiniteIdeleGroup.fractionalIdeal (extension K L a).2 =
      FractionalIdealGroup.extension K L
        (FiniteIdeleGroup.fractionalIdeal a.2) by
      change IdeleGroup.fractionalIdeal (extension K L a) =
        FractionalIdealGroup.extension K L
          (IdeleGroup.fractionalIdeal a)
      exact IdeleGroup.fractionalIdeal_extension K L a,
    fractionalIdealAbsoluteNorm_extension,
    ← FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm]

end IdeleGroup

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteUnramifiedTower
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

noncomputable local instance instanceFiniteUnramifiedTower1Field :
    CatalanProofSupport.instanceType (@Ideal.Quotient.field) := @Ideal.Quotient.field


universe u v w

def IsUnramifiedAtFinitePlaces
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 L),
    Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal

namespace IsUnramifiedAtFinitePlaces

theorem refl
    (K : Type u) [Field K] [NumberField K] :
    IsUnramifiedAtFinitePlaces K K := by
  intro P
  change Algebra.FormallyUnramified (𝓞 K) (Localization P.asIdeal.primeCompl)
  infer_instance

variable
    {k : Type u} {K : Type v} {F : Type w}
    [Field k] [NumberField k]
    [Field K] [NumberField K]
    [Field F] [NumberField F]
    [Algebra k K] [Algebra k F] [Algebra K F]
    [IsScalarTower k K F]

theorem trans
    (hkK : IsUnramifiedAtFinitePlaces k K)
    (hKF : IsUnramifiedAtFinitePlaces K F) :
    IsUnramifiedAtFinitePlaces k F := by
  intro P
  let p : HeightOneSpectrum (𝓞 K) :=
    finitePlaceBelow (K := K) P
  let hPp : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let : Module.Finite (𝓞 k) (𝓞 K) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := K)
  let : Module.Finite (𝓞 K) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := K) (L := F)
  let : Module.Finite (𝓞 k) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := F)
  let hkKp :
      Algebra.IsUnramifiedAt (𝓞 k) p.asIdeal :=
    hkK p
  let hKFP :
      Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal :=
    hKF P
  have hLower :
      p.asIdeal.ramificationIdx (𝓞 k) = 1 :=
    Ideal.ramificationIdx_eq_one p.asIdeal (𝓞 k)
  have hUpper :
      P.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    Ideal.ramificationIdx_eq_one P.asIdeal (𝓞 K)
  have hTower :
      P.asIdeal.ramificationIdx (𝓞 k) =
        p.asIdeal.ramificationIdx (𝓞 k) *
          P.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower
      (R := 𝓞 k) p.asIdeal P.asIdeal
  have hTop :
      P.asIdeal.ramificationIdx (𝓞 k) = 1 := by
    rw [hTower, hLower, hUpper, one_mul]
  have hBasePrime :
      P.asIdeal.under (𝓞 k) ≠ ⊥ := by
    simpa only [finitePlaceBelow_asIdeal] using
      (finitePlaceBelow (K := k) P).ne_bot
  let : Finite ((𝓞 k) ⧸ P.asIdeal.under (𝓞 k)) :=
    Ring.HasFiniteQuotients.finiteQuotient hBasePrime
  let :
      PerfectField (P.asIdeal.under (𝓞 k)).ResidueField :=
    PerfectField.ofFinite
  exact
    (Ideal.ramificationIdx_eq_one_iff
      (R := 𝓞 k) (S := 𝓞 F) (q := P.asIdeal)).1 hTop

theorem top
    (hkF : IsUnramifiedAtFinitePlaces k F) :
    IsUnramifiedAtFinitePlaces K F := by
  intro P
  let :
      Algebra.IsUnramifiedAt (𝓞 k) P.asIdeal :=
    hkF P
  exact
    Algebra.IsUnramifiedAt.of_restrictScalars
      (𝓞 k) P.asIdeal

theorem bot
    (hkF : IsUnramifiedAtFinitePlaces k F) :
    IsUnramifiedAtFinitePlaces k K := by
  intro p
  let : Module.Finite (𝓞 k) (𝓞 K) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := K)
  let : Module.Finite (𝓞 K) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := K) (L := F)
  let : Module.Finite (𝓞 k) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := F)
  obtain ⟨⟨P, hPprime, hPp⟩⟩ :=
    p.asIdeal.nonempty_primesOver (S := 𝓞 F)
  let : P.IsPrime := hPprime
  let : P.LiesOver p.asIdeal := hPp
  have hPne : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P
  let P' : HeightOneSpectrum (𝓞 F) :=
    { asIdeal := P
      isPrime := hPprime
      ne_bot := hPne }
  let :
      Algebra.IsUnramifiedAt (𝓞 k) P :=
    hkF P'
  have hTop :
      P.ramificationIdx (𝓞 k) = 1 :=
    Ideal.ramificationIdx_eq_one P (𝓞 k)
  have hTower :
      P.ramificationIdx (𝓞 k) =
        p.asIdeal.ramificationIdx (𝓞 k) *
          P.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower
      (R := 𝓞 k) p.asIdeal P
  have hLower :
      p.asIdeal.ramificationIdx (𝓞 k) = 1 :=
    (mul_eq_one.mp (hTower.symm.trans hTop)).1
  have hBasePrime :
      p.asIdeal.under (𝓞 k) ≠ ⊥ := by
    simpa only [finitePlaceBelow_asIdeal] using
      (finitePlaceBelow (K := k) p).ne_bot
  let : Finite ((𝓞 k) ⧸ p.asIdeal.under (𝓞 k)) :=
    Ring.HasFiniteQuotients.finiteQuotient hBasePrime
  let :
      PerfectField (p.asIdeal.under (𝓞 k)).ResidueField :=
    PerfectField.ofFinite
  exact
    (Ideal.ramificationIdx_eq_one_iff
      (R := 𝓞 k) (S := 𝓞 K) (q := p.asIdeal)).1 hLower

end IsUnramifiedAtFinitePlaces
end
end

