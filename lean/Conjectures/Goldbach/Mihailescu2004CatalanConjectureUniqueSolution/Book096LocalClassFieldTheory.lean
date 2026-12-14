import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book090LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book091LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book093GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.LubinTate.FiniteLevel.HigherUnitLevelEquiv
section
noncomputable section

open scoped Polynomial IntermediateField

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

theorem
    standardLubinTatePrimitivePolynomial_map_levelCoefficientHom_splits
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    ((standardLubinTatePrimitivePolynomial F π n).map
      (standardLubinTateLevelCoefficientHom hπ n)).Splits := by
  classical
  let target := standardLubinTateLevelCompleteDVF hπ n
  let p :=
    (standardLubinTatePrimitivePolynomial F π n).map
      (standardLubinTateLevelCoefficientHom hπ n)
  let root :
      standardLubinTateUnitParameter F n →
        target.valuationSubring :=
    fun a =>
      standardLubinTatePrimitivePointIntegerAction hπ n
        (standardLubinTateUnitParameterChosenRepresentative F n a)
  have hpmonic : p.Monic := by
    exact
      (standardLubinTatePrimitivePolynomial_monic F π n).map
        (standardLubinTateLevelCoefficientHom hπ n)
  have hpne : p ≠ 0 := hpmonic.ne_zero
  have hroot (a : standardLubinTateUnitParameter F n) :
      p.eval (root a) = 0 := by
    apply standardLubinTateLevelIntegerToSeparableClosure_injective hπ n
    rw [map_zero]
    simp only [p, Polynomial.eval_map]
    rw [Polynomial.hom_eval₂,
      standardLubinTateLevelIntegerToSeparableClosure_comp_coefficientHom]
    simpa [p, root, Polynomial.IsRoot,
      standardLubinTatePrimitivePolynomialOverField,
      standardLubinTatePrimitiveRootAction,
      Polynomial.eval_map, Polynomial.eval₂_map] using
        standardLubinTatePrimitiveRootAction_isRoot hπ n
          (standardLubinTateUnitParameterChosenRepresentative F n a)
  have hroot_mem (a : standardLubinTateUnitParameter F n) :
      root a ∈ p.roots :=
    (Polynomial.mem_roots hpne).2 (hroot a)
  have hroot_injective : Function.Injective root := by
    intro a b hab
    apply standardLubinTateUnitParameterLevelRoot_injective F hπ n
    change
      ((root a).val : standardLubinTateLevelField hπ n) =
        ((root b).val : standardLubinTateLevelField hπ n)
    exact congrArg Subtype.val hab
  let := Fintype.ofFinite (standardLubinTateUnitParameter F n)
  let rootEmbedding :
      standardLubinTateUnitParameter F n ↪ target.valuationSubring :=
    ⟨root, hroot_injective⟩
  let roots : Finset target.valuationSubring :=
    Finset.univ.map rootEmbedding
  have hroots_le : roots.1 ≤ p.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hz
    exact hroot_mem a
  have hroots_card :
      roots.card =
        (Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n := by
    calc
      roots.card =
          Fintype.card (standardLubinTateUnitParameter F n) := by
        simp [roots, rootEmbedding]
      _ = Nat.card (standardLubinTateUnitParameter F n) :=
        Nat.card_eq_fintype_card.symm
      _ = _ := standardLubinTateUnitParameter_natCard F n
  have hpdegree :
      p.natDegree =
        (Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n := by
    calc
      p.natDegree =
          (standardLubinTatePrimitivePolynomial F π n).natDegree := by
        simpa [p] using
          (standardLubinTatePrimitivePolynomial_monic F π n).natDegree_map
            (standardLubinTateLevelCoefficientHom hπ n)
      _ =
          (Nat.card F.residueField - 1) *
            Nat.card F.residueField ^ n :=
        standardLubinTatePrimitivePolynomial_natDegree F π n
  apply Polynomial.splits_iff_card_roots.mpr
  apply Nat.le_antisymm
  · exact Polynomial.card_roots' p
  · rw [hpdegree, ← hroots_card]
    exact Multiset.card_le_card hroots_le

private theorem
    standardLubinTatePolynomialIterate_derivative_eval₂_succ
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ) :
    Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n)
        (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePolynomialIterate F π (i + 1)).derivative =
      (standardLubinTateLevelCoefficientHom hπ n
            (Nat.card F.residueField : F.valuationSubring) *
          standardLubinTatePrimitivePointIterateInteger hπ n i ^
            (Nat.card F.residueField - 1) +
        standardLubinTateLevelCoefficientHom hπ n π) *
      Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n)
        (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePolynomialIterate F π i).derivative := by
  rw [standardLubinTatePolynomialIterate_succ,
    Polynomial.derivative_comp, Polynomial.eval₂_mul,
    Polynomial.eval₂_comp, standardLubinTatePolynomial,
    Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp [standardLubinTatePrimitivePointIterateInteger]
  ring

private theorem standardLubinTate_iterate_derivative_factor_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ) (hi : i ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateLevelCoefficientHom hπ n
              (Nat.card F.residueField : F.valuationSubring) *
            standardLubinTatePrimitivePointIterateInteger hπ n i ^
              (Nat.card F.residueField - 1) +
          standardLubinTateLevelCoefficientHom hπ n π) =
      (((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let y := standardLubinTatePrimitivePointIterateInteger hπ n i
  let q := Nat.card F.residueField
  let d := (q - 1) * q ^ n
  have hqres :
      F.residueMap (q : F.valuationSubring) = 0 := by
    let := Fintype.ofFinite F.residueField
    change (Nat.card F.residueField : F.residueField) = 0
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero F.residueField
  have hqmem :
      (q : F.valuationSubring) ∈ F.maximalIdeal :=
    (F.toCompleteDVF.residue_eq_zero_iff
      (q : F.valuationSubring)).1 hqres
  have hqid : π ∣ (q : F.valuationSubring) := by
    simpa using
      (F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
        hπ 1).1 (by simpa using hqmem)
  rcases hqid with ⟨c, hc⟩
  have hyval :
      IsDiscreteValuationRing.addVal target.valuationSubring y =
        (q ^ i : ℕ) := by
    simpa [target, y, q] using
      standardLubinTatePrimitivePointIterateInteger_addVal hπ n i hi
  have hymem : y ∈ target.maximalIdeal := by
    have hymemPow : y ∈ target.maximalIdeal ^ 1 := by
      apply
        (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge y 1).2
      rw [hyval]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero i (Nat.ne_of_gt
          (Nat.zero_lt_one.trans
            (Finite.one_lt_card : 1 < Nat.card F.residueField))))
    simpa using hymemPow
  have hqsubpos : 0 < q - 1 :=
    Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt hqsubpos)
  have hypowmem : y ^ (q - 1) ∈ target.maximalIdeal := by
    rw [hr, pow_succ]
    exact target.maximalIdeal.mul_mem_left (y ^ r) hymem
  have hzmem :
      standardLubinTateLevelCoefficientHom hπ n c *
          y ^ (q - 1) ∈ target.maximalIdeal :=
    target.maximalIdeal.mul_mem_left
      (standardLubinTateLevelCoefficientHom hπ n c) hypowmem
  have hunit :
      IsUnit
        (1 + standardLubinTateLevelCoefficientHom hπ n c *
          y ^ (q - 1)) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.isUnit_one_add_of_mem_maximalIdeal_pow
        target (n := 1) le_rfl
        (standardLubinTateLevelCoefficientHom hπ n c *
          y ^ (q - 1)) (by
            simpa only [pow_one] using hzmem)
  have hfactor :
      standardLubinTateLevelCoefficientHom hπ n
            (q : F.valuationSubring) * y ^ (q - 1) +
          standardLubinTateLevelCoefficientHom hπ n π =
        standardLubinTateLevelCoefficientHom hπ n π *
          (1 + standardLubinTateLevelCoefficientHom hπ n c *
            y ^ (q - 1)) := by
    rw [hc, map_mul]
    ring
  rw [hfactor, IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff).2 hunit, add_zero]
  simpa [target, q, d, standardLubinTateLevelCoefficientHom] using
    standardLubinTateBaseUniformizerInteger_map_addVal hπ n

private theorem
    standardLubinTatePolynomialIterate_derivative_eval₂_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ) (hi : i ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (standardLubinTatePrimitivePointInteger hπ n)
          (standardLubinTatePolynomialIterate F π i).derivative) =
      ((i * ((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n) : ℕ) : ℕ∞) := by
  induction i with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ i ih =>
      have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
      rw [standardLubinTatePolynomialIterate_derivative_eval₂_succ,
        IsDiscreteValuationRing.addVal_mul,
        standardLubinTate_iterate_derivative_factor_addVal hπ n i hi',
        ih hi']
      exact_mod_cast
        (by
          ring :
          (Nat.card F.residueField - 1) *
                Nat.card F.residueField ^ n +
              i * ((Nat.card F.residueField - 1) *
                Nat.card F.residueField ^ n) =
            (i + 1) * ((Nat.card F.residueField - 1) *
              Nat.card F.residueField ^ n))

theorem standardLubinTatePrimitivePolynomial_derivative_eval₂_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (standardLubinTatePrimitivePointInteger hπ n)
          (standardLubinTatePrimitivePolynomial F π n).derivative) =
      ((n * ((Nat.card F.residueField - 1) *
              Nat.card F.residueField ^ n) +
          (Nat.card F.residueField - 2) *
              Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let q := Nat.card F.residueField
  let y := standardLubinTatePrimitivePointIterateInteger hπ n n
  have hqsubres :
      F.residueMap ((q - 1 : ℕ) : F.valuationSubring) =
        ((q - 1 : ℕ) : F.residueField) := by
    exact map_natCast F.residueMap (q - 1)
  have hqsubres_ne :
      F.residueMap (q - 1 : ℕ) ≠ 0 := by
    let := Fintype.ofFinite F.residueField
    rw [hqsubres]
    have hqzero : (q : F.residueField) = 0 := by
      change (Nat.card F.residueField : F.residueField) = 0
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_card_eq_zero F.residueField
    rw [Nat.cast_sub
      (Nat.le_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField)), hqzero]
    simp
  have hqsubunitBase :
      IsUnit ((q - 1 : ℕ) : F.valuationSubring) :=
    (F.toCompleteDVF.residue_ne_zero_iff_isUnit
      ((q - 1 : ℕ) : F.valuationSubring)).1 hqsubres_ne
  have hqsubunitTarget :
      IsUnit
        (standardLubinTateLevelCoefficientHom hπ n
          ((q - 1 : ℕ) : F.valuationSubring)) :=
    hqsubunitBase.map
      (standardLubinTateLevelCoefficientHom hπ n)
  have hyval :
      IsDiscreteValuationRing.addVal target.valuationSubring y =
        (q ^ n : ℕ) := by
    simpa [target, q, y] using
      standardLubinTatePrimitivePointIterateInteger_addVal
        hπ n n le_rfl
  rw [standardLubinTatePrimitivePolynomial,
    Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_C, add_zero, Polynomial.eval₂_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow]
  rw [IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff).2 hqsubunitTarget,
    zero_add, IsDiscreteValuationRing.addVal_pow]
  change
    (q - 1 - 1) •
          IsDiscreteValuationRing.addVal target.valuationSubring y +
        IsDiscreteValuationRing.addVal target.valuationSubring
          (Polynomial.eval₂
            (standardLubinTateLevelCoefficientHom hπ n)
            (standardLubinTatePrimitivePointInteger hπ n)
            (standardLubinTatePolynomialIterate F π n).derivative) =
      ((n * ((q - 1) * q ^ n) + (q - 2) * q ^ n : ℕ) : ℕ∞)
  rw [hyval,
    standardLubinTatePolynomialIterate_derivative_eval₂_addVal
      hπ n n le_rfl]
  simp only [nsmul_eq_mul]
  exact_mod_cast
    (by
      ring :
      (q - 2) * q ^ n +
          n * ((q - 1) * q ^ n) =
        n * ((q - 1) * q ^ n) +
          (q - 2) * q ^ n)

theorem
    standardLubinTatePrimitivePolynomial_map_levelCoefficientHom_derivative_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    {y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring}
    (hy :
      y ∈
        ((standardLubinTatePrimitivePolynomial F π n).map
          (standardLubinTateLevelCoefficientHom hπ n)).roots) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (((standardLubinTatePrimitivePolynomial F π n).map
          (standardLubinTateLevelCoefficientHom hπ n)).derivative.eval y) =
      ((n * ((Nat.card F.residueField - 1) *
              Nat.card F.residueField ^ n) +
          (Nat.card F.residueField - 2) *
              Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  let L := standardLubinTateLevelField hπ n
  let target := standardLubinTateLevelCompleteDVF hπ n
  let p :=
    (standardLubinTatePrimitivePolynomial F π n).map
      (standardLubinTateLevelCoefficientHom hπ n)
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  have hpne : p ≠ 0 :=
    ((standardLubinTatePrimitivePolynomial_monic F π n).map
      (standardLubinTateLevelCoefficientHom hπ n)).ne_zero
  have hyeval : p.eval y = 0 :=
    (Polynomial.mem_roots hpne).1 (by simpa [p] using hy)
  have hymin :
      Polynomial.aeval (y.val : L)
        (minpoly K (standardLubinTateLevelPowerBasis hπ n).gen) = 0 := by
    rw [standardLubinTateLevelPowerBasis_minpoly]
    let ι : target.valuationSubring →+* L :=
      target.valuation.valuationSubring.subtype
    have hyevalL := congrArg ι hyeval
    rw [map_zero] at hyevalL
    simp only [p, Polynomial.eval_map] at hyevalL
    rw [Polynomial.hom_eval₂] at hyevalL
    have hcomp :
        ι.comp (standardLubinTateLevelCoefficientHom hπ n) =
          (algebraMap K L).comp (algebraMap F.valuationSubring K) := by
      apply RingHom.ext
      intro a
      exact standardLubinTateLevelCoefficientHom_apply hπ n a
    rw [hcomp] at hyevalL
    simpa [ι, p, Polynomial.aeval_def,
      standardLubinTatePrimitivePolynomialOverField,
      Polynomial.eval_map, Polynomial.eval₂_map] using hyevalL
  obtain ⟨sigma, hsigma⟩ :=
    minpoly.exists_algEquiv_of_root'
      (Algebra.IsAlgebraic.isAlgebraic
        (standardLubinTateLevelPowerBasis hπ n).gen)
      hymin
  let r :=
    valuationSubringAutOfUniqueExtension
      (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
        hπ n) sigma
  have r_comp :
      r.toRingHom.comp (standardLubinTateLevelCoefficientHom hπ n) =
        standardLubinTateLevelCoefficientHom hπ n := by
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply]
    apply Subtype.ext
    change
      sigma (algebraMap K L (a : K)) =
        algebraMap K L (a : K)
    exact sigma.commutes (a : K)
  have r_lambda : r lambda = y := by
    apply Subtype.ext
    change
      sigma (standardLubinTateLevelPowerBasis hπ n).gen = (y.val : L)
    simpa [standardLubinTateLevelGenerator, lambda] using hsigma
  have heval :
      r (p.derivative.eval lambda) =
        p.derivative.eval y := by
    simp only [p, Polynomial.derivative_map, Polynomial.eval_map]
    change
      r.toRingHom
          (Polynomial.eval₂
            (standardLubinTateLevelCoefficientHom hπ n) lambda
            (standardLubinTatePrimitivePolynomial F π n).derivative) =
        Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePrimitivePolynomial F π n).derivative
    rw [Polynomial.hom_eval₂, r_comp,
      show r.toRingHom lambda = y from r_lambda]
  calc
    IsDiscreteValuationRing.addVal target.valuationSubring
        (p.derivative.eval y) =
      IsDiscreteValuationRing.addVal target.valuationSubring
        (r (p.derivative.eval lambda)) := by rw [heval]
    _ =
      IsDiscreteValuationRing.addVal target.valuationSubring
        (p.derivative.eval lambda) :=
      addVal_valuationSubringAutOfUniqueExtension
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n) sigma (p.derivative.eval lambda)
    _ = _ := by
      simpa [p, lambda, Polynomial.derivative_map,
        Polynomial.eval_map] using
        standardLubinTatePrimitivePolynomial_derivative_eval₂_addVal
          hπ n

theorem standardLubinTatePrimitivePolynomial_derivativeExponent_eq
    (F : LocalField.{u, v} K) (n : ℕ) :
    n * ((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) +
        (Nat.card F.residueField - 2) *
          Nat.card F.residueField ^ n =
      (n + 1) * ((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) -
        Nat.card F.residueField ^ n := by
  let q := Nat.card F.residueField
  have hq : 2 ≤ q :=
    (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqsub : q - 1 = (q - 2) + 1 := by
    omega
  have hsum :
      (n + 1) * ((q - 1) * q ^ n) =
        q ^ n +
          (n * ((q - 1) * q ^ n) + (q - 2) * q ^ n) := by
    rw [hqsub]
    ring
  change
    n * ((q - 1) * q ^ n) + (q - 2) * q ^ n =
      (n + 1) * ((q - 1) * q ^ n) - q ^ n
  rw [hsum, Nat.add_sub_cancel_left]

noncomputable def
    standardLubinTateChangedPrimitivePolynomialInCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
      hπ u n).valuationSubring[X] :=
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  ((standardLubinTatePrimitivePolynomial F
      (standardLubinTateChangedUniformizer F π u) n).map
    (standardLubinTateLevelCoefficientHom hπ' n)).map
      (standardLubinTateChangedLevelToCompositumIntegerMap hπ u n)

noncomputable def
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
      hπ u n).valuationSubring :=
  standardLubinTateLevelToChangedLevelCompositumIntegerMap hπ u n
    (standardLubinTatePrimitivePointInteger hπ n)

noncomputable def
    standardLubinTateChangedPrimitivePointInCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
      hπ u n).valuationSubring :=
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  standardLubinTateChangedLevelToCompositumIntegerMap hπ u n
    (standardLubinTatePrimitivePointInteger hπ' n)

private theorem
    standardLubinTateChangedLevelCompositum_coefficientHom_eq
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedLevelToCompositumIntegerMap hπ u n).comp
        (standardLubinTateLevelCoefficientHom
          (standardLubinTateChangedUniformizer_isUniformizer hπ u) n) =
    (standardLubinTateLevelToChangedLevelCompositumIntegerMap
        hπ u n).comp
        (standardLubinTateLevelCoefficientHom hπ n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : SMul L M := (inferInstance : Algebra L M).toSMul
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L) (A := M) rfl
  let : SMul L' M := (inferInstance : Algebra L' M).toSMul
  let : IsScalarTower K L' M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L') (A := M) rfl
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  apply Subtype.ext
  rw [
    standardLubinTateChangedLevelToCompositumIntegerMap_apply_coe,
    standardLubinTateLevelToChangedLevelCompositumIntegerMap_apply_coe]
  change
    algebraMap L' M
        ((standardLubinTateLevelCoefficientHom
          (standardLubinTateChangedUniformizer_isUniformizer hπ u) n a).val :
          L') =
      algebraMap L M
        ((standardLubinTateLevelCoefficientHom hπ n a).val : L)
  rw [standardLubinTateLevelCoefficientHom_apply,
    standardLubinTateLevelCoefficientHom_apply]
  rw [← IsScalarTower.algebraMap_apply K L' M,
    ← IsScalarTower.algebraMap_apply K L M]

theorem standardLubinTateChangedPrimitivePolynomialInCompositum_monic
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedPrimitivePolynomialInCompositum
      hπ u n).Monic := by
  exact
    ((standardLubinTatePrimitivePolynomial_monic F
      (standardLubinTateChangedUniformizer F π u) n).map
        (standardLubinTateLevelCoefficientHom
          (standardLubinTateChangedUniformizer_isUniformizer hπ u)
          n)).map
      (standardLubinTateChangedLevelToCompositumIntegerMap hπ u n)

theorem standardLubinTateChangedPrimitivePolynomialInCompositum_splits
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedPrimitivePolynomialInCompositum
      hπ u n).Splits := by
  exact
    (standardLubinTatePrimitivePolynomial_map_levelCoefficientHom_splits
      (standardLubinTateChangedUniformizer_isUniformizer hπ u) n).map
        (standardLubinTateChangedLevelToCompositumIntegerMap hπ u n)

theorem
    standardLubinTateChangedPrimitivePolynomialInCompositum_natDegree_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedPrimitivePolynomialInCompositum
      hπ u n).natDegree ≠ 0 := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  change
    ((((standardLubinTatePrimitivePolynomial F
        (standardLubinTateChangedUniformizer F π u) n).map
      (standardLubinTateLevelCoefficientHom hπ' n)).map
        (standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n)).natDegree ≠ 0)
  rw [
    ((standardLubinTatePrimitivePolynomial_monic F
      (standardLubinTateChangedUniformizer F π u) n).map
        (standardLubinTateLevelCoefficientHom hπ' n)).natDegree_map,
    (standardLubinTatePrimitivePolynomial_monic F
      (standardLubinTateChangedUniformizer F π u) n).natDegree_map,
    standardLubinTatePrimitivePolynomial_natDegree]
  exact mul_ne_zero
    (Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (pow_ne_zero n
      (Nat.ne_of_gt
        (Nat.zero_lt_one.trans
          (Finite.one_lt_card : 1 < Nat.card F.residueField))))

private theorem
    standardLubinTateChangedPrimitivePolynomialInCompositum_eval_original
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateChangedPrimitivePolynomialInCompositum
        hπ u n).eval
        (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
          hπ u n) =
      standardLubinTateLevelToChangedLevelCompositumIntegerMap hπ u n
        (Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (standardLubinTatePrimitivePointInteger hπ n)
          (standardLubinTatePrimitivePolynomial F
            (standardLubinTateChangedUniformizer F π u) n)) := by
  rw [standardLubinTateChangedPrimitivePolynomialInCompositum,
    Polynomial.eval_map, Polynomial.eval₂_map]
  rw [Polynomial.hom_eval₂]
  rw [standardLubinTateChangedLevelCompositum_coefficientHom_eq]
  rfl

theorem
    standardLubinTateChangedPrimitivePolynomialInCompositum_eval_addVal_ge
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    ((standardLubinTateLevelToChangedLevelCompositumRamificationIndex
          hπ u n *
        (((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) * (n + 2)) : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        ((standardLubinTateChangedPrimitivePolynomialInCompositum
          hπ u n).eval
          (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
            hπ u n)) := by
  let oldValue :=
    Polynomial.eval₂
      (standardLubinTateLevelCoefficientHom hπ n)
      (standardLubinTatePrimitivePointInteger hπ n)
      (standardLubinTatePrimitivePolynomial F
        (standardLubinTateChangedUniformizer F π u) n)
  have hlower :=
    standardLubinTateChangedPrimitivePolynomial_eval_addVal_ge
      hπ u n hu
  have hscaled :=
    nsmul_le_nsmul_right hlower
      (standardLubinTateLevelToChangedLevelCompositumRamificationIndex
        hπ u n)
  have hmap :=
    standardLubinTateLevelToChangedLevelCompositum_addVal
      hπ u n oldValue
  rw [
    standardLubinTateChangedPrimitivePolynomialInCompositum_eval_original]
  rw [hmap]
  simpa [oldValue, nsmul_eq_mul] using hscaled

theorem
    standardLubinTateChangedPrimitivePolynomialInCompositum_derivative_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    {beta :
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring}
    (hbeta :
      beta ∈
        (standardLubinTateChangedPrimitivePolynomialInCompositum
          hπ u n).roots) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        ((standardLubinTateChangedPrimitivePolynomialInCompositum
          hπ u n).derivative.eval beta) =
      standardLubinTateChangedLevelToCompositumRamificationIndex hπ u n •
        ((n * ((Nat.card F.residueField - 1) *
                Nat.card F.residueField ^ n) +
            (Nat.card F.residueField - 2) *
                Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let p :=
    (standardLubinTatePrimitivePolynomial F
      (standardLubinTateChangedUniformizer F π u) n).map
        (standardLubinTateLevelCoefficientHom hπ' n)
  let j :=
    standardLubinTateChangedLevelToCompositumIntegerMap hπ u n
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    have hfield :=
      congrArg (fun z : target.valuationSubring =>
        (z : standardLubinTateChangedLevelCompositumField hπ u n)) hab
    change
      standardLubinTateChangedLevelToCompositum hπ u n
          (a.val : standardLubinTateChangedLevelField hπ u n) =
        standardLubinTateChangedLevelToCompositum hπ u n
          (b.val : standardLubinTateChangedLevelField hπ u n) at hfield
    exact
      (standardLubinTateChangedLevelToCompositum
        hπ u n).injective hfield
  have hroots :
      (p.map j).roots = p.roots.map j :=
    (standardLubinTatePrimitivePolynomial_map_levelCoefficientHom_splits
      hπ' n).roots_map_of_injective hj
  have hbeta' : beta ∈ (p.map j).roots := by
    simpa [p, j,
      standardLubinTateChangedPrimitivePolynomialInCompositum] using
        hbeta
  rw [hroots] at hbeta'
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hbeta'
  have hderivative :
      (standardLubinTateChangedPrimitivePolynomialInCompositum
          hπ u n).derivative.eval beta =
        j (p.derivative.eval y) := by
    rw [← hxy]
    simp [standardLubinTateChangedPrimitivePolynomialInCompositum,
      p, j, Polynomial.derivative_map, Polynomial.eval_map]
  rw [hderivative]
  rw [
    standardLubinTateChangedLevelToCompositum_addVal hπ u n
      (p.derivative.eval y)]
  rw [
    standardLubinTatePrimitivePolynomial_map_levelCoefficientHom_derivative_addVal
      hπ' n hy]

private theorem
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex_pos
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    0 <
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
        hπ u n := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  let : Module.IsTorsionFree
      level.valuationSubring target.valuationSubring :=
    Module.IsTorsionFree.of_smul_eq_zero fun a b hab => by
      rw [Algebra.smul_def] at hab
      rcases mul_eq_zero.mp hab with ha | hb
      · exact Or.inl (integerMap_injective level.toDVF target.toDVF ha)
      · exact Or.inr hb
  change
    0 <
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        level.toDVF target.toDVF
  exact
    LocalFieldTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_pos
      level target

theorem
    exists_standardLubinTateChangedPrimitiveRootInCompositum_close
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    ∃ beta :
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring,
      beta ∈
          (standardLubinTateChangedPrimitivePolynomialInCompositum
            hπ u n).roots ∧
        ((standardLubinTateLevelToChangedLevelCompositumRamificationIndex
              hπ u n *
            Nat.card F.residueField ^ n : ℕ) : ℕ∞) <
          IsDiscreteValuationRing.addVal
            (standardLubinTateChangedLevelCompositumCompleteDVF
              hπ u n).valuationSubring
            (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
                hπ u n -
              beta) := by
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let p :=
    standardLubinTateChangedPrimitivePolynomialInCompositum hπ u n
  let alpha :=
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
      hπ u n
  let q := Nat.card F.residueField
  let d := (q - 1) * q ^ n
  let derivativeExponent :=
    n * d + (q - 2) * q ^ n
  let e :=
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex
      hπ u n
  obtain ⟨beta, hbeta, hproximity⟩ :=
    Polynomial.Splits.exists_root_addVal_eval_le_sub_add_derivative
      p
      (standardLubinTateChangedPrimitivePolynomialInCompositum_splits
        hπ u n)
      (standardLubinTateChangedPrimitivePolynomialInCompositum_monic
        hπ u n)
      (standardLubinTateChangedPrimitivePolynomialInCompositum_natDegree_ne_zero
        hπ u n)
      alpha
  refine ⟨beta, hbeta, ?_⟩
  have hevaluation :
      ((e * (d * (n + 2)) : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (p.eval alpha) := by
    simpa [target, p, alpha, q, d, e] using
      standardLubinTateChangedPrimitivePolynomialInCompositum_eval_addVal_ge
        hπ u n hu
  have hderivative :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (p.derivative.eval beta) =
        ((e * derivativeExponent : ℕ) : ℕ∞) := by
    rw [
      standardLubinTateChangedPrimitivePolynomialInCompositum_derivative_addVal
        hπ u n hbeta,
      ←
        standardLubinTateLevelToChangedLevelCompositumRamificationIndex_eq
          hπ u n]
    simp [q, d, derivativeExponent, e, nsmul_eq_mul]
    ring
  have hcombined :
      ((e * (d * (n + 2)) : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
            (alpha - beta) +
          ((e * derivativeExponent : ℕ) : ℕ∞) := by
    exact hevaluation.trans (hproximity.trans_eq (by rw [hderivative]))
  have hsubtracted :
      ((e * (d * (n + 2)) : ℕ) : ℕ∞) -
          ((e * derivativeExponent : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (alpha - beta) := by
    rw [tsub_le_iff_right]
    exact hcombined
  have hq : 2 ≤ q :=
    (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqPred : q = (q - 1) + 1 := by
    omega
  have hqPredPred : q - 1 = (q - 2) + 1 := by
    omega
  have hqPower :
      q ^ (n + 1) = d + q ^ n := by
    calc
      q ^ (n + 1) = q ^ n * q := by
        rw [pow_succ]
      _ = q ^ n * ((q - 1) + 1) :=
        congrArg (fun z => q ^ n * z) hqPred
      _ = d + q ^ n := by
        dsimp [d]
        ring
  have hdSplit :
      d = (q - 2) * q ^ n + q ^ n := by
    calc
      d = (q - 1) * q ^ n := rfl
      _ = ((q - 2) + 1) * q ^ n :=
        congrArg (fun z => z * q ^ n) hqPredPred
      _ = (q - 2) * q ^ n + q ^ n := by
        ring
  have hdepth :
      d * (n + 2) = q ^ (n + 1) + derivativeExponent := by
    calc
      d * (n + 2) =
          n * d + d + d := by
        ring
      _ =
          (d + q ^ n) +
            (n * d + (q - 2) * q ^ n) := by
        rw [hdSplit]
        ring
      _ = q ^ (n + 1) + derivativeExponent := by
        rw [hqPower]
  have hdepthScaled :
      e * (d * (n + 2)) =
        e * q ^ (n + 1) + e * derivativeExponent := by
    rw [hdepth]
    ring
  have hnatSub :
      e * (d * (n + 2)) - e * derivativeExponent =
        e * q ^ (n + 1) := by
    rw [hdepthScaled, Nat.add_sub_cancel_right]
  have hdeep :
      ((e * q ^ (n + 1) : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (alpha - beta) := by
    have h := hsubtracted
    rw [← ENat.natCast_sub, hnatSub] at h
    exact h
  have hqpow : q ^ n < q ^ (n + 1) :=
    pow_lt_pow_right₀
      (Finite.one_lt_card : 1 < Nat.card F.residueField)
      (Nat.lt_succ_self n)
  have hepos : 0 < e := by
    simpa [e] using
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex_pos
        hπ u n
  have hstrictNat : e * q ^ n < e * q ^ (n + 1) :=
    Nat.mul_lt_mul_of_pos_left hqpow hepos
  have hstrict :
      ((e * q ^ n : ℕ) : ℕ∞) <
        ((e * q ^ (n + 1) : ℕ) : ℕ∞) := by
    exact (ENat.natCast_lt_natCast).2 hstrictNat
  exact hstrict.trans_le hdeep

private theorem
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum_displacement_addVal_le
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (σ :
      Gal(standardLubinTateChangedLevelCompositumField hπ u n / K))
    (hne :
      valuationSubringAutOfUniqueExtension
          (standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueDVFValuationExtension
            hπ u n)
          σ
          (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
            hπ u n) ≠
        standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
          hπ u n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueDVFValuationExtension
              hπ u n)
            σ
            (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
              hπ u n) -
          standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
            hπ u n) ≤
      ((standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n *
          Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let alpha :=
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
      hπ u n
  have hmiddle :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        F.toCompleteDVF.toDVF level.toDVF :=
    standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
      hπ n
  have htarget :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        F.toCompleteDVF.toDVF target.toDVF :=
    standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueDVFValuationExtension
      hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : SMul L M := (inferInstance : Algebra L M).toSMul
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L) (A := M) rfl
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  let tau : Gal(L / K) := σ.restrictNormal L
  have hrestrict :=
    valuationSubringAutOfUniqueExtension_integerMap_restrictNormal
      (base := F.toCompleteDVF.toDVF)
      (middle := level.toDVF)
      (target := target.toDVF)
      hmiddle htarget σ lambda
  have hneLevel :
      valuationSubringAutOfUniqueExtension hmiddle tau lambda ≠
        lambda := by
    intro heq
    apply hne
    change
      valuationSubringAutOfUniqueExtension htarget σ
          (integerMap level.toDVF target.toDVF lambda) =
        integerMap level.toDVF target.toDVF lambda
    rw [hrestrict, heq]
  have hlevel :=
    standardLubinTateGal_displacement_addVal_le_of_ne
      F hπ n tau hneLevel
  have hdisplacement :
      valuationSubringAutOfUniqueExtension htarget σ alpha - alpha =
        integerMap level.toDVF target.toDVF
          (valuationSubringAutOfUniqueExtension hmiddle tau lambda -
            lambda) := by
    change
      valuationSubringAutOfUniqueExtension htarget σ
            (integerMap level.toDVF target.toDVF lambda) -
          integerMap level.toDVF target.toDVF lambda =
        integerMap level.toDVF target.toDVF
          (valuationSubringAutOfUniqueExtension hmiddle tau lambda -
            lambda)
    rw [hrestrict]
    exact
      ((integerMap level.toDVF target.toDVF).map_sub
        (valuationSubringAutOfUniqueExtension hmiddle tau lambda)
        lambda).symm
  rw [hdisplacement]
  change
    IsDiscreteValuationRing.addVal target.valuationSubring
        (standardLubinTateLevelToChangedLevelCompositumIntegerMap hπ u n
          (valuationSubringAutOfUniqueExtension hmiddle tau lambda -
            lambda)) ≤
      ((standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n *
          Nat.card F.residueField ^ n : ℕ) : ℕ∞)
  rw [
    standardLubinTateLevelToChangedLevelCompositum_addVal
      hπ u n
      (valuationSubringAutOfUniqueExtension hmiddle tau lambda - lambda)]
  have hscaled :=
    nsmul_le_nsmul_right hlevel
      (standardLubinTateLevelToChangedLevelCompositumRamificationIndex
        hπ u n)
  simpa only [nsmul_eq_mul, Nat.cast_mul] using hscaled

private theorem
    standardLubinTateChangedPrimitiveRootInCompositum_mem_changedRestrict
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    {beta :
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring}
    (hbeta :
      beta ∈
        (standardLubinTateChangedPrimitivePolynomialInCompositum
          hπ u n).roots) :
    (beta : standardLubinTateChangedLevelCompositumField hπ u n) ∈
      IntermediateField.restrict
        (le_sup_right :
          standardLubinTateChangedLevelField hπ u n ≤
            standardLubinTateChangedLevelCompositumField hπ u n) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let p :=
    (standardLubinTatePrimitivePolynomial F
      (standardLubinTateChangedUniformizer F π u) n).map
        (standardLubinTateLevelCoefficientHom hπ' n)
  let j :=
    standardLubinTateChangedLevelToCompositumIntegerMap hπ u n
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    have hfield :=
      congrArg (fun z : target.valuationSubring =>
        (z : standardLubinTateChangedLevelCompositumField hπ u n)) hab
    change
      standardLubinTateChangedLevelToCompositum hπ u n
          (a.val : standardLubinTateChangedLevelField hπ u n) =
        standardLubinTateChangedLevelToCompositum hπ u n
          (b.val : standardLubinTateChangedLevelField hπ u n) at hfield
    exact
      (standardLubinTateChangedLevelToCompositum
        hπ u n).injective hfield
  have hroots :
      (p.map j).roots = p.roots.map j :=
    (standardLubinTatePrimitivePolynomial_map_levelCoefficientHom_splits
      hπ' n).roots_map_of_injective hj
  have hbeta' : beta ∈ (p.map j).roots := by
    simpa [p, j,
      standardLubinTateChangedPrimitivePolynomialInCompositum] using
        hbeta
  rw [hroots] at hbeta'
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hbeta'
  rw [IntermediateField.mem_restrict]
  change
    (((beta :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K)) ∈
        standardLubinTateChangedLevelField hπ u n
  rw [← hy,
    standardLubinTateChangedLevelToCompositumIntegerMap_apply_coe,
    standardLubinTateChangedLevelToCompositum_coe]
  exact y.val.property

private theorem
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum_fixed_of_fixed_close
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    {beta :
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring}
    (hclose :
      ((standardLubinTateLevelToChangedLevelCompositumRamificationIndex
              hπ u n *
            Nat.card F.residueField ^ n : ℕ) : ℕ∞) <
        IsDiscreteValuationRing.addVal
          (standardLubinTateChangedLevelCompositumCompleteDVF
            hπ u n).valuationSubring
          (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
              hπ u n -
            beta))
    (σ :
      Gal(standardLubinTateChangedLevelCompositumField hπ u n / K))
    (hfix :
      σ (beta :
        standardLubinTateChangedLevelCompositumField hπ u n) =
        (beta :
          standardLubinTateChangedLevelCompositumField hπ u n)) :
    σ
        (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
          hπ u n :
          standardLubinTateChangedLevelCompositumField hπ u n) =
      (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
        hπ u n :
        standardLubinTateChangedLevelCompositumField hπ u n) := by
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  have htarget :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        F.toCompleteDVF.toDVF target.toDVF :=
    standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueDVFValuationExtension
      hπ u n
  let alpha :=
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
      hπ u n
  have hfixInteger :
      valuationSubringAutOfUniqueExtension htarget σ beta = beta := by
    apply Subtype.ext
    simpa only [
      valuationSubringAutOfUniqueExtension_apply_coe] using hfix
  have hfixedInteger :
      valuationSubringAutOfUniqueExtension htarget σ alpha = alpha := by
    apply
      valuationSubringAutOfUniqueExtension_eq_of_fixed_of_close
        htarget σ alpha beta hfixInteger
    intro hne
    exact
      (standardLubinTateOriginalPrimitivePointInChangedLevelCompositum_displacement_addVal_le
        hπ u n σ hne).trans_lt hclose
  have hfixedField := congrArg Subtype.val hfixedInteger
  simpa only [
    valuationSubringAutOfUniqueExtension_apply_coe] using hfixedField

public theorem
    standardLubinTateHigherUnit_restrict_changedLevel_eq_originalLevel
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    IntermediateField.restrict
        (le_sup_right :
          standardLubinTateChangedLevelField hπ u n ≤
            standardLubinTateChangedLevelCompositumField hπ u n) =
      IntermediateField.restrict
        (le_sup_left :
          standardLubinTateLevelField hπ n ≤
            standardLubinTateChangedLevelCompositumField hπ u n) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let oldLevel : IntermediateField K M :=
    IntermediateField.restrict (le_sup_left : L ≤ M)
  let changedLevel : IntermediateField K M :=
    IntermediateField.restrict (le_sup_right : L' ≤ M)
  let alpha :=
    standardLubinTateOriginalPrimitivePointInChangedLevelCompositum
      hπ u n
  let : FiniteDimensional K M :=
    standardLubinTateChangedLevelCompositumField_finiteDimensional
      hπ u n
  let : IsGalois K M :=
    standardLubinTateChangedLevelCompositumField_isGalois hπ u n
  obtain ⟨beta, hbeta, hclose⟩ :=
    exists_standardLubinTateChangedPrimitiveRootInCompositum_close
      hπ u n hu
  have hstabilizer :
      ∀ σ : Gal(M / K),
        σ (beta : M) = (beta : M) →
          σ (alpha : M) = (alpha : M) := by
    intro σ hfix
    exact
      standardLubinTateOriginalPrimitivePointInChangedLevelCompositum_fixed_of_fixed_close
        hπ u n hclose σ hfix
  have hadjoin :
      K⟮(alpha : M)⟯ ≤ K⟮(beta : M)⟯ :=
    adjoin_le_adjoin_of_forall_fixed_imp_fixed
      (alpha : M) (beta : M) hstabilizer
  have hbetaChanged : (beta : M) ∈ changedLevel := by
    exact
      standardLubinTateChangedPrimitiveRootInCompositum_mem_changedRestrict
        hπ u n hbeta
  have hbetaAdjoinLe : K⟮(beta : M)⟯ ≤ changedLevel := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hbetaChanged
  have halphaChanged : (alpha : M) ∈ changedLevel := by
    exact
      hbetaAdjoinLe
        (hadjoin
          (IntermediateField.mem_adjoin_simple_self K (alpha : M)))
  let oldEquiv : L ≃ₐ[K] oldLevel :=
    IntermediateField.restrictAlgEquiv (le_sup_left : L ≤ M)
  let changedEquiv : L' ≃ₐ[K] changedLevel :=
    IntermediateField.restrictAlgEquiv (le_sup_right : L' ≤ M)
  let oldPowerBasis : PowerBasis K oldLevel :=
    (standardLubinTateLevelPowerBasis hπ n).map oldEquiv
  let oldInclusion : oldLevel →ₐ[K] M := oldLevel.val
  have hgen :
      oldInclusion oldPowerBasis.gen = (alpha : M) := by
    simp only [oldPowerBasis, PowerBasis.map_gen]
    change
      standardLubinTateLevelToChangedLevelCompositum hπ u n
          (standardLubinTateLevelGenerator hπ n) =
        ((standardLubinTateLevelToChangedLevelCompositumIntegerMap
              hπ u n
              (standardLubinTatePrimitivePointInteger hπ n) :
            (standardLubinTateChangedLevelCompositumCompleteDVF
              hπ u n).valuationSubring) :
          M)
    rw [
      standardLubinTateLevelToChangedLevelCompositumIntegerMap_apply_coe]
    rfl
  have hgenComap :
      oldPowerBasis.gen ∈
        changedLevel.toSubalgebra.comap oldInclusion := by
    change oldInclusion oldPowerBasis.gen ∈ changedLevel
    rw [hgen]
    exact halphaChanged
  have hadjoinLe :
      Algebra.adjoin K ({oldPowerBasis.gen} : Set oldLevel) ≤
        changedLevel.toSubalgebra.comap oldInclusion := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hgenComap
  have holdLeChanged : oldLevel ≤ changedLevel := by
    intro x hx
    let xOld : oldLevel := ⟨x, hx⟩
    have hxAdjoin :
        xOld ∈ Algebra.adjoin K
          ({oldPowerBasis.gen} : Set oldLevel) := by
      rw [oldPowerBasis.adjoin_gen_eq_top]
      trivial
    have hxComap := hadjoinLe hxAdjoin
    change oldInclusion xOld ∈ changedLevel at hxComap
    simpa [oldInclusion, xOld] using hxComap
  let q := Nat.card F.residueField
  let d := (q - 1) * q ^ n
  have hfinrankOld :
      Module.finrank K oldLevel = d := by
    calc
      Module.finrank K oldLevel =
          Module.finrank K L :=
        oldEquiv.toLinearEquiv.finrank_eq.symm
      _ = d := by
        simpa [L, q, d] using
          standardLubinTateLevelField_finrank hπ n
  have hfinrankChanged :
      Module.finrank K changedLevel = d := by
    calc
      Module.finrank K changedLevel =
          Module.finrank K L' :=
        changedEquiv.toLinearEquiv.finrank_eq.symm
      _ = d := by
        simpa [L', hπ', q, d] using
          standardLubinTateLevelField_finrank hπ' n
  have heq : oldLevel = changedLevel :=
    IntermediateField.eq_of_le_of_finrank_eq
      holdLeChanged (hfinrankOld.trans hfinrankChanged.symm)
  exact heq.symm

noncomputable def standardLubinTateHigherUnitChangedLevelAlgEquiv
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    standardLubinTateChangedLevelField hπ u n ≃ₐ[K]
      standardLubinTateLevelField hπ n := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let oldLevel : IntermediateField K M :=
    IntermediateField.restrict (le_sup_left : L ≤ M)
  let changedLevel : IntermediateField K M :=
    IntermediateField.restrict (le_sup_right : L' ≤ M)
  let oldEquiv : L ≃ₐ[K] oldLevel :=
    IntermediateField.restrictAlgEquiv (le_sup_left : L ≤ M)
  let changedEquiv : L' ≃ₐ[K] changedLevel :=
    IntermediateField.restrictAlgEquiv (le_sup_right : L' ≤ M)
  have heq : changedLevel = oldLevel := by
    exact
      standardLubinTateHigherUnit_restrict_changedLevel_eq_originalLevel
        hπ u n hu
  exact
    changedEquiv.trans
      ((IntermediateField.equivOfEq heq).trans oldEquiv.symm)

theorem
    standardLubinTateUnitFactorFieldUnit_mem_standardNormSubgroup_of_mem_higher
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    standardLubinTateUnitFactorFieldUnit F u ∈
      standardLubinTateNormSubgroup hπ n :=
  standardLubinTateUnitFactorFieldUnit_mem_standardNormSubgroup_of_algEquiv
    hπ u n
      (standardLubinTateHigherUnitChangedLevelAlgEquiv
        hπ u n hu)

end LubinTate

end
end


-- ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.PadicMultiplicativeArtinComparison
section
noncomputable section

open scoped ValuativeRel

namespace LocalClassFieldTheory

open LubinTate
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

noncomputable def padicCompletedChangedUniformizerNegativePrimeUnit
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedChangedUniformizerFixedField p u n)ˣ :=
  Units.mk0
    (-padicCompletedChangedUniformizerPrimeElement p u n)
    (by
      let D := padicCompletedChangedUniformizerFixedField p u n
      let M := padicCompletedStandardChangedCompositum p u n
      let : NontriviallyNormedField D :=
        finiteExtensionSpectralNormedField ℚ_[p] D
      let : ValuativeRel D :=
        finiteExtensionSpectralValuativeRel ℚ_[p] D
      let : IsNonarchimedeanLocalField D :=
        finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
      let : NontriviallyNormedField M :=
        finiteExtensionSpectralNormedField ℚ_[p] M
      let : ValuativeRel M :=
        finiteExtensionSpectralValuativeRel ℚ_[p] M
      let : IsNonarchimedeanLocalField M :=
        finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
      apply neg_ne_zero.mpr
      exact
        (padicCompletedChangedUniformizerPrimeElement_isUniformizer_in_changedField_and_compositum
          p u n).1.ne_zero)

@[simp]
theorem padicCompletedChangedUniformizerNegativePrimeUnit_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedChangedUniformizerNegativePrimeUnit p n u :
      padicCompletedChangedUniformizerFixedField p u n) =
      -padicCompletedChangedUniformizerPrimeElement p u n :=
  rfl

theorem padicCompletedChangedUniformizerNegativePrimeUnit_norm
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    normUnits ℚ_[p]
        (padicCompletedChangedUniformizerFixedField p u n)
        (padicCompletedChangedUniformizerNegativePrimeUnit p n u) =
      standardLubinTateChangedUniformizerUnit
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u := by
  apply Units.ext
  simpa only [normUnits_apply_coe,
    padicCompletedChangedUniformizerNegativePrimeUnit_coe] using
    (padicCompletedChangedUniformizer_norm_neg_primeElement p u n).trans
      (standardLubinTateChangedUniformizerUnit_coe
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u).symm

theorem padicCompletedChangedUniformizerNegativePrimeUnit_valuationMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    IsNonarchimedeanLocalField.valuationMap D
        (Additive.ofMul
          (padicCompletedChangedUniformizerNegativePrimeUnit p n u)) =
      -1 := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  obtain ⟨htheta, _⟩ :=
    padicCompletedChangedUniformizerPrimeElement_isUniformizer_in_changedField_and_compositum
      p u n
  have hnegative :
      (localCompleteDVF D).valuation.IsUniformizer
        (-padicCompletedChangedUniformizerPrimeElement p u n : D) := by
    simpa only [Valuation.IsUniformizer.iff,
      (localCompleteDVF D).valuation.map_neg] using htheta
  let negativeInteger : (localCompleteDVF D).valuationSubring :=
    ⟨-padicCompletedChangedUniformizerPrimeElement p u n,
      hnegative.val_lt_one.le⟩
  have hunit :
      padicCompletedChangedUniformizerNegativePrimeUnit p n u =
        IsNonarchimedeanLocalField.uniformizerFieldUnit
          D negativeInteger hnegative := by
    apply Units.ext
    rfl
  rw [hunit]
  exact
    IsNonarchimedeanLocalField.valuationMap_uniformizerFieldUnit
      D negativeInteger hnegative

private theorem abelianArtinAtInverseFrobenius (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : Kˣ) (σ : Gal(L / K))
    (hv : IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) = -1)
    (hf : σ = (arithmeticFrobeniusOfUnramifiedValuation K L)⁻¹) :
    abelianLocalArtinMonoidHom K L x = σ := by
  rw [abelianLocalArtinMonoidHom_eq_frobenius_zpow, hv, zpow_neg_one, ← hf]

private theorem
    padicCompletedChangedUniformizerRelativeArtin_negativePrimeOfUnramified
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    ∀ [_hunram : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n)],
    abelianLocalArtinMonoidHom (padicCompletedChangedUniformizerFixedField p u n) (padicCompletedStandardChangedCompositum p u n)
        (padicCompletedChangedUniformizerNegativePrimeUnit p n u) =
      padicCompletedChangedUniformizerRelativeArtinCandidate p u n := by
  intro hunram
  apply abelianArtinAtInverseFrobenius
    (padicCompletedChangedUniformizerFixedField p u n) (padicCompletedStandardChangedCompositum p u n)
    (padicCompletedChangedUniformizerNegativePrimeUnit p n u)
    (padicCompletedChangedUniformizerRelativeArtinCandidate p u n)
  · exact padicCompletedChangedUniformizerNegativePrimeUnit_valuationMap p n u
  · exact padicCompletedChangedUniformizerRelativeArtinCandidate_eq_inverseArithmeticFrobenius p u n

theorem
    padicCompletedChangedUniformizerRelativeArtin_negativePrime
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    abelianLocalArtinMonoidHom (padicCompletedChangedUniformizerFixedField p u n) (padicCompletedStandardChangedCompositum p u n)
        (padicCompletedChangedUniformizerNegativePrimeUnit p n u) =
      padicCompletedChangedUniformizerRelativeArtinCandidate p u n := by
  exact @padicCompletedChangedUniformizerRelativeArtin_negativePrimeOfUnramified p _ n u
    (padicCompletedStandardChangedCompositum_isUnramifiedValuedExtension p u n)

section PadicStandardLevelRestriction

theorem padicArtinStandardLevel_normal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Normal ℚ_[p]
      (standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :=
  (standardLubinTateLevelField_isGalois (F := padicLocalField p)
    (padicMultiplicativeLubinTateSeries_isUniformizer p) n).to_normal

noncomputable local instance instancePadicMultiplicativeArtinComparison1PadicArtinStandardLevel_normal :
    CatalanProofSupport.instanceType (@padicArtinStandardLevel_normal) := @padicArtinStandardLevel_normal


theorem
    padicCompletedChangedUniformizerRelativeArtinCandidate_restrict_standardLevel
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let T := standardLubinTateLevelField hπ n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : Algebra T M :=
      (padicStandardLevelToCompletedChangedCompositum
        p u n).toRingHom.toAlgebra
    letI : IsScalarTower ℚ_[p] T M :=
      IsScalarTower.of_algebraMap_eq'
        (padicStandardLevelToCompletedChangedCompositum p u n).comp_algebraMap.symm
    ((AlgEquiv.restrictNormalHom T).comp
        (AlgEquiv.restrictScalarsHom ℚ_[p]))
        (padicCompletedChangedUniformizerRelativeArtinCandidate
          p u n) =
      standardLubinTateUnitParameterEquivGal
        (padicLocalField p) hπ n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let T := standardLubinTateLevelField hπ n
  let M := padicCompletedStandardChangedCompositum p u n
  let : Algebra T M :=
    (padicStandardLevelToCompletedChangedCompositum
      p u n).toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] T M :=
    IsScalarTower.of_algebraMap_eq'
      (padicStandardLevelToCompletedChangedCompositum p u n).comp_algebraMap.symm
  apply AlgEquiv.ext
  intro x
  apply (algebraMap T M).injective
  rw [MonoidHom.comp_apply, AlgEquiv.restrictScalarsHom_apply]
  change
    algebraMap T M
        (AlgEquiv.restrictNormal
          ((AlgEquiv.restrictScalarsHom ℚ_[p])
            (padicCompletedChangedUniformizerRelativeArtinCandidate p u n)) T x) =
      algebraMap T M
        (standardLubinTateUnitParameterEquivGal
          (padicLocalField p) hπ n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x)
  rw [AlgEquiv.restrictNormal_commutes]
  change
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n
        (padicStandardLevelToCompletedChangedCompositum p u n x) =
      padicStandardLevelToCompletedChangedCompositum p u n
        (standardLubinTateUnitParameterEquivGal
          (padicLocalField p) hπ n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x)
  rw [
    padicCompletedChangedUniformizerRelativeArtinCandidate_apply,
    padicCompletedChangedUniformizerArtinCandidate_standardLevel]
  exact congrArg
    (fun σ : Gal(T / ℚ_[p]) =>
      padicStandardLevelToCompletedChangedCompositum p u n (σ x))
    (standardLubinTateUnitParameterEquivGal_apply (padicLocalField p) hπ n
      (standardLubinTateUnitParameterClass (padicLocalField p) n u)).symm

end PadicStandardLevelRestriction

theorem padicMultiplicativeAbelianLocalArtin_baseUniformizer
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateBaseUniformizerUnit hπ) =
      1 := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois
      (padicLocalField p) hπ n
  have hnorm :=
    standardLubinTateBaseUniformizerUnit_mem_normSubgroup hπ n
  change
    standardLubinTateBaseUniformizerUnit hπ ∈
      localNormSubgroup ℚ_[p] L at hnorm
  rw [← abelianLocalArtinMonoidHom_ker, MonoidHom.mem_ker] at hnorm
  exact hnorm

theorem padicMultiplicativeAbelianLocalArtin_eq_uniformizerUnitPart
    (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℚ_[p]ˣ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    abelianLocalArtinMonoidHom ℚ_[p] L x =
      abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit F
          (CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
            F.toCompleteDVF hπ x)) := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let φ := abelianLocalArtinMonoidHom ℚ_[p] L
  let ϖ : ℚ_[p]ˣ := standardLubinTateBaseUniformizerUnit hπ
  let u : F.valuationSubringˣ :=
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
      F.toCompleteDVF hπ x
  let e : ℤ :=
    CompleteDVF.uniformizerValueExponent F.toCompleteDVF hπ x
  have hϖone : φ ϖ = 1 := by
    simpa only [φ, ϖ] using
      padicMultiplicativeAbelianLocalArtin_baseUniformizer p n
  have huField :
      standardLubinTateUnitFactorFieldUnit F u =
        x * ϖ ^ (-e) := by
    apply Units.ext
    simpa only [
      u, e, ϖ,
      standardLubinTateUnitFactorFieldUnit_coe,
      CompleteDVF.coe_valuationSubringUnitsToFieldUnits_apply,
      CompleteDVF.higherPrincipalUnitGroup.coe_valuationSubringUnitFieldUnitHom_apply,
      standardLubinTateBaseUniformizerUnit] using
      congrArg (fun z : ℚ_[p]ˣ => (z : ℚ_[p]))
        (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
          F.toCompleteDVF hπ x)
  calc
    φ x = φ x * φ ϖ ^ (-e) := by
      rw [hϖone, one_zpow, mul_one]
    _ = φ (x * ϖ ^ (-e)) := by
      rw [map_mul, map_zpow]
    _ = φ (standardLubinTateUnitFactorFieldUnit F u) := by
      rw [huField]

theorem padicMultiplicativeAbelianLocalArtin_changedUniformizer
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateChangedUniformizerUnit hπ u) =
      abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) := by
  let F := padicLocalField p
  let π : F.valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let hπ : F.toCompleteDVF.valuation.IsUniformizer (π : ℚ_[p]) :=
    padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField (F := F) (π := π) hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois
      F hπ n
  have hchanged :
      standardLubinTateChangedUniformizerUnit hπ u =
        standardLubinTateUnitFactorFieldUnit F u *
          standardLubinTateBaseUniformizerUnit hπ :=
    standardLubinTateChangedUniformizerUnit_eq_unit_mul (F := F) hπ u
  calc
    abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateChangedUniformizerUnit hπ u) =
        abelianLocalArtinMonoidHom ℚ_[p] L
          (standardLubinTateUnitFactorFieldUnit F u *
            standardLubinTateBaseUniformizerUnit hπ) :=
      congrArg (abelianLocalArtinMonoidHom ℚ_[p] L) hchanged
    _ = abelianLocalArtinMonoidHom ℚ_[p] L
          (standardLubinTateUnitFactorFieldUnit F u) := by
      rw [map_mul, padicMultiplicativeAbelianLocalArtin_baseUniformizer p n,
        mul_one]

theorem padicMultiplicativeAbelianLocalArtin_eq_unitParameter
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] T :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    abelianLocalArtinMonoidHom ℚ_[p] T
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) =
      standardLubinTateUnitParameterEquivGal
        (padicLocalField p) hπ n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let T := standardLubinTateLevelField hπ n
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : FiniteDimensional ℚ_[p] T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] T :=
    standardLubinTateLevelField_isAbelianGalois
      (padicLocalField p) hπ n
  let : Algebra T M :=
    (padicStandardLevelToCompletedChangedCompositum
      p u n).toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] T M :=
    IsScalarTower.of_algebraMap_eq'
      (padicStandardLevelToCompletedChangedCompositum p u n).comp_algebraMap.symm
  let : FiniteDimensional D M :=
    FiniteDimensional.right ℚ_[p] D M
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower
      ℚ_[p] D M
  have hnormRestriction :=
    DFunLike.congr_fun
      (abelianLocalArtinMonoidHom_norm_restriction
        ℚ_[p] D T M)
      (padicCompletedChangedUniformizerNegativePrimeUnit p n u)
  have hrelative :
      abelianLocalArtinMonoidHom D M
          (padicCompletedChangedUniformizerNegativePrimeUnit p n u) =
        padicCompletedChangedUniformizerRelativeArtinCandidate p u n :=
    padicCompletedChangedUniformizerRelativeArtin_negativePrime p n u
  have hrestrict :
      ((AlgEquiv.restrictNormalHom T).comp
          (AlgEquiv.restrictScalarsHom ℚ_[p]))
          (padicCompletedChangedUniformizerRelativeArtinCandidate p u n) =
        standardLubinTateUnitParameterEquivGal
          (padicLocalField p) hπ n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) :=
    padicCompletedChangedUniformizerRelativeArtinCandidate_restrict_standardLevel
      p n u
  have hnorm :
      normUnits ℚ_[p] D
          (padicCompletedChangedUniformizerNegativePrimeUnit p n u) =
        standardLubinTateChangedUniformizerUnit hπ u :=
    padicCompletedChangedUniformizerNegativePrimeUnit_norm p n u
  have hchanged :
      abelianLocalArtinMonoidHom ℚ_[p] T
          (standardLubinTateChangedUniformizerUnit hπ u) =
        abelianLocalArtinMonoidHom ℚ_[p] T
          (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) :=
    padicMultiplicativeAbelianLocalArtin_changedUniformizer p n u
  have h :
      standardLubinTateUnitParameterEquivGal
          (padicLocalField p) hπ n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) =
        abelianLocalArtinMonoidHom ℚ_[p] T
          (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) := by
    simpa only [MonoidHom.comp_apply, hrelative, hrestrict, hnorm, hchanged] using
      hnormRestriction
  exact h.symm

theorem padicMultiplicativeAbelianLocalArtin_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] T :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    abelianLocalArtinMonoidHom ℚ_[p] T
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u)
        (padicMultiplicativePrimitiveRoot p n) =
      (padicMultiplicativePrimitiveRoot p n) ^
        (PadicInt.toZModPow (n + 1)
          ((padicIntEquivValuationSubring p).symm
            (u : (padicLocalField p).valuationSubring))).val := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] T :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  have hArtin :
      abelianLocalArtinMonoidHom ℚ_[p] T
          (standardLubinTateUnitFactorFieldUnit F u) =
        standardLubinTateUnitParameterEquivGal F hπ n
          (standardLubinTateUnitParameterClass F n u) :=
    padicMultiplicativeAbelianLocalArtin_eq_unitParameter p n u
  exact
    (congrArg (fun σ : Gal(T / ℚ_[p]) =>
      σ (padicMultiplicativePrimitiveRoot p n)) hArtin).trans
      (padicMultiplicativePrimitiveRoot_unitParameterGaloisAction p n u)

theorem
    padicMultiplicativeAbelianLocalArtin_eq_one_of_mem_higherPrincipalUnitGroup
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup
        (padicLocalField p).toCompleteDVF (n + 1)) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) =
      1 := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois
      (padicLocalField p) hπ n
  have hnorm :=
    standardLubinTateUnitFactorFieldUnit_mem_standardNormSubgroup_of_mem_higher
      hπ u n hu
  change
    standardLubinTateUnitFactorFieldUnit (padicLocalField p) u ∈
      localNormSubgroup ℚ_[p] L at hnorm
  rw [← abelianLocalArtinMonoidHom_ker, MonoidHom.mem_ker] at hnorm
  exact hnorm

noncomputable def padicMultiplicativeArtinUnitParameterHom
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTateUnitParameter (padicLocalField p) n →*
      Gal((standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p]) := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  letI : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  letI : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  exact
    QuotientGroup.lift
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))
      ((abelianLocalArtinMonoidHom ℚ_[p] L).comp
        (CompleteDVF.valuationSubringUnitsToFieldUnits F.toCompleteDVF))
      (fun u hu => by
        change
          abelianLocalArtinMonoidHom ℚ_[p] L
              (standardLubinTateUnitFactorFieldUnit F u) =
            1
        exact
          padicMultiplicativeAbelianLocalArtin_eq_one_of_mem_higherPrincipalUnitGroup
            p n u hu)

@[simp]
theorem padicMultiplicativeArtinUnitParameterHom_apply_class
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    padicMultiplicativeArtinUnitParameterHom p n
        (standardLubinTateUnitParameterClass F n u) =
      abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit F u) := by
  dsimp only
  rfl

theorem padicMultiplicativeArtinUnitParameterHom_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective (padicMultiplicativeArtinUnitParameterHom p n) := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let φ := abelianLocalArtinMonoidHom ℚ_[p] L
  intro σ
  obtain ⟨x, hx⟩ :=
    abelianLocalArtinMonoidHom_surjective ℚ_[p] L σ
  let u : F.valuationSubringˣ :=
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
      F.toCompleteDVF hπ x
  refine
    ⟨standardLubinTateUnitParameterClass F n u, ?_⟩
  rw [padicMultiplicativeArtinUnitParameterHom_apply_class]
  calc
    φ (standardLubinTateUnitFactorFieldUnit F u) =
        φ x := by
      simpa only [φ, u] using
        (padicMultiplicativeAbelianLocalArtin_eq_uniformizerUnitPart
          p n x).symm
    _ = σ := hx

noncomputable def padicMultiplicativeArtinUnitParameterEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTateUnitParameter (padicLocalField p) n ≃*
      Gal((standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) / ℚ_[p]) := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  letI : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  letI : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  refine
    MulEquiv.ofBijective
      (padicMultiplicativeArtinUnitParameterHom p n) ?_
  apply
    (Nat.bijective_iff_surjective_and_card
      (padicMultiplicativeArtinUnitParameterHom p n)).2
  refine
    ⟨padicMultiplicativeArtinUnitParameterHom_surjective p n, ?_⟩
  rw [
    standardLubinTateUnitParameter_natCard F n,
    ← standardLubinTateLevelField_finrank hπ n,
    ← standardLubinTateLevelField_natCard_gal hπ n]

@[simp]
theorem padicMultiplicativeArtinUnitParameterEquiv_apply_class
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    padicMultiplicativeArtinUnitParameterEquiv p n
        (standardLubinTateUnitParameterClass F n u) =
      abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit F u) := by
  dsimp only
  rfl

noncomputable def
    padicMultiplicativeUniformizerHigherPrincipalUnitSubgroup
    (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup ℚ_[p]ˣ :=
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  Subgroup.zpowers (standardLubinTateBaseUniformizerUnit hπ) ⊔
    (CompleteDVF.higherPrincipalUnitGroup
      F.toCompleteDVF (n + 1)).map
        (CompleteDVF.valuationSubringUnitsToFieldUnits F.toCompleteDVF)

theorem padicMultiplicativeAbelianLocalArtin_ker
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    (abelianLocalArtinMonoidHom ℚ_[p] L).ker =
      padicMultiplicativeUniformizerHigherPrincipalUnitSubgroup p n := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let φ := abelianLocalArtinMonoidHom ℚ_[p] L
  let ϖ : ℚ_[p]ˣ := standardLubinTateBaseUniformizerUnit hπ
  let H : Subgroup F.valuationSubringˣ :=
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)
  let j : F.valuationSubringˣ →* ℚ_[p]ˣ :=
    CompleteDVF.valuationSubringUnitsToFieldUnits F.toCompleteDVF
  change φ.ker = Subgroup.zpowers ϖ ⊔ H.map j
  apply le_antisymm
  · intro x hx
    let u : F.valuationSubringˣ :=
      CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
        F.toCompleteDVF hπ x
    let e : ℤ :=
      CompleteDVF.uniformizerValueExponent F.toCompleteDVF hπ x
    have hxArtin : φ x = 1 :=
      MonoidHom.mem_ker.mp hx
    have hreduce :
        φ x = φ (standardLubinTateUnitFactorFieldUnit F u) := by
      simpa only [φ, u] using
        padicMultiplicativeAbelianLocalArtin_eq_uniformizerUnitPart
          p n x
    have huArtin :
        φ (standardLubinTateUnitFactorFieldUnit F u) = 1 :=
      hreduce.symm.trans hxArtin
    have huClass :
        standardLubinTateUnitParameterClass F n u = 1 := by
      apply (padicMultiplicativeArtinUnitParameterEquiv p n).injective
      rw [
        padicMultiplicativeArtinUnitParameterEquiv_apply_class,
        map_one]
      exact huArtin
    have hu : u ∈ H := by
      exact
        (QuotientGroup.eq_one_iff (N := H) u).1 huClass
    have huMap : j u ∈ H.map j :=
      ⟨u, hu, rfl⟩
    have hunit :
        j u ∈ Subgroup.zpowers ϖ ⊔ H.map j :=
      (show H.map j ≤ Subgroup.zpowers ϖ ⊔ H.map j from le_sup_right)
        huMap
    have hpow :
        ϖ ^ e ∈ Subgroup.zpowers ϖ ⊔ H.map j :=
      (show Subgroup.zpowers ϖ ≤
          Subgroup.zpowers ϖ ⊔ H.map j from le_sup_left)
        (Subgroup.zpow_mem_zpowers ϖ e)
    have huField :
        j u = x * ϖ ^ (-e) := by
      apply Units.ext
      simpa only [
        j, u, e, ϖ,
        CompleteDVF.coe_valuationSubringUnitsToFieldUnits_apply,
        CompleteDVF.higherPrincipalUnitGroup.coe_valuationSubringUnitFieldUnitHom_apply,
        standardLubinTateBaseUniformizerUnit] using
        congrArg (fun z : ℚ_[p]ˣ => (z : ℚ_[p]))
          (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
            F.toCompleteDVF hπ x)
    have hxDecomposition :
        x = j u * ϖ ^ e := by
      rw [huField]
      simp [mul_assoc]
    rw [hxDecomposition]
    exact
      (Subgroup.zpowers ϖ ⊔ H.map j).mul_mem hunit hpow
  · apply sup_le
    · apply Subgroup.zpowers_le_of_mem
      rw [MonoidHom.mem_ker]
      simpa only [φ, ϖ] using
        padicMultiplicativeAbelianLocalArtin_baseUniformizer p n
    · rintro _ ⟨u, hu, rfl⟩
      rw [MonoidHom.mem_ker]
      change
        abelianLocalArtinMonoidHom ℚ_[p] L
            (standardLubinTateUnitFactorFieldUnit F u) =
          1
      exact
        padicMultiplicativeAbelianLocalArtin_eq_one_of_mem_higherPrincipalUnitGroup
          p n u hu

theorem
    padicMultiplicativeLocalNormSubgroup_eq_uniformizerHigherPrincipalUnitSubgroup
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    localNormSubgroup ℚ_[p] L =
      padicMultiplicativeUniformizerHigherPrincipalUnitSubgroup p n := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  calc
    localNormSubgroup ℚ_[p] L =
        (abelianLocalArtinMonoidHom ℚ_[p] L).ker :=
      (abelianLocalArtinMonoidHom_ker ℚ_[p] L).symm
    _ = padicMultiplicativeUniformizerHigherPrincipalUnitSubgroup p n :=
      padicMultiplicativeAbelianLocalArtin_ker p n

theorem
    padicMultiplicativeAbelianLocalArtin_eq_unitParameter_of_mem_higherPrincipalUnitGroup
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup
        (padicLocalField p).toCompleteDVF (n + 1)) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) =
      (standardLubinTateUnitParameterEquivGal
        (padicLocalField p) hπ n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u))⁻¹ := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois
      (padicLocalField p) hπ n
  have hArtin :
      abelianLocalArtinMonoidHom ℚ_[p] L
          (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) =
        1 :=
    padicMultiplicativeAbelianLocalArtin_eq_one_of_mem_higherPrincipalUnitGroup
      p n u hu
  have hParameter :
      standardLubinTateUnitParameterClass (padicLocalField p) n u = 1 := by
    exact
      (QuotientGroup.eq_one_iff
        (N :=
          CompleteDVF.higherPrincipalUnitGroup
            (padicLocalField p).toCompleteDVF (n + 1)) u).2 hu
  calc
    abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u) = 1 :=
      hArtin
    _ = (standardLubinTateUnitParameterEquivGal
        (padicLocalField p) hπ n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u))⁻¹ := by
      rw [hParameter, map_one, inv_one]

theorem
    padicMultiplicativeAbelianLocalArtin_primitiveRoot_of_mem_higherPrincipalUnitGroup
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup
        (padicLocalField p).toCompleteDVF (n + 1)) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional ℚ_[p] L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois ℚ_[p] L :=
      standardLubinTateLevelField_isAbelianGalois
        (padicLocalField p) hπ n
    (abelianLocalArtinMonoidHom ℚ_[p] L
        (standardLubinTateUnitFactorFieldUnit (padicLocalField p) u))
        (padicMultiplicativePrimitiveRoot p n) =
      padicMultiplicativePrimitiveRoot p n ^
        (PadicInt.toZModPow (p := p) (n + 1)
          ((padicIntEquivValuationSubring p).symm
            ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
              (padicLocalField p).valuationSubring))).val := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois
      (padicLocalField p) hπ n
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  have hArtin :
      abelianLocalArtinMonoidHom ℚ_[p] L
          (standardLubinTateUnitFactorFieldUnit F u) =
        (standardLubinTateUnitParameterEquivGal F hπ n
          (standardLubinTateUnitParameterClass F n u))⁻¹ :=
    padicMultiplicativeAbelianLocalArtin_eq_unitParameter_of_mem_higherPrincipalUnitGroup
      p n u hu
  exact
    (congrArg (fun σ : Gal(L / ℚ_[p]) =>
      σ (padicMultiplicativePrimitiveRoot p n)) hArtin).trans
      (padicMultiplicativePrimitiveRoot_galoisAction p n u)

end LocalClassFieldTheory

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SupportedIdelePowerLocalUnitQuotient
section
open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

noncomputable def quotientEquivOfSurjectiveWithKernel
    {G H : Type*} [Group G] [Group H]
    (f : G →* H)
    (N : Subgroup G) [N.Normal]
    (hf : Function.Surjective f)
    (hker : f.ker = N) :
    G ⧸ N ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

def supportedIdelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :=
  (idelePowerLocalUnitSubgroup (K := K) n S T).comap
    (IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))).subtype

theorem idelePowerLocalUnitSubgroup_le_supportedAt
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
  intro a ha
  rw [IdeleGroup.mem_supportedAt_iff]
  intro v hv
  apply
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T a).mp ha).2.2 v
  simpa using hv

def supportedIdelePowerClassMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) →*
      ((
        ∀ w : InfinitePlace K,
          w.Completionˣ ⧸
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range) ×
        (∀ v : ↥S,
          (v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)) where
  toFun a :=
    (fun w =>
      QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          w.Completionˣ →* w.Completionˣ).range
        (IdeleGroup.infiniteComponent w a.1),
     fun v =>
      QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          (v.1.adicCompletion K)ˣ →*
            (v.1.adicCompletion K)ˣ).range
        (IdeleGroup.finiteComponent v.1 a.1))
  map_one' := by
    apply Prod.ext
    · funext w
      apply (QuotientGroup.eq_one_iff _).mpr
      apply
        (MonoidHom.mem_range
          (G := w.Completionˣ)).mpr
      refine ⟨1, ?_⟩
      rw [powMonoidHom_apply, one_pow]
      exact (IdeleGroup.infiniteComponent w).map_one.symm
    · funext v
      simp
  map_mul' a b := by
    apply Prod.ext
    · funext w
      change
        QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range
            (IdeleGroup.infiniteComponent w (a.1 * b.1)) =
          QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                w.Completionˣ →* w.Completionˣ).range
              (IdeleGroup.infiniteComponent w a.1) *
            QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                w.Completionˣ →* w.Completionˣ).range
              (IdeleGroup.infiniteComponent w b.1)
      rw [map_mul, map_mul]
    · funext v
      simp

theorem supportedIdelePowerClassMap_ker
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (supportedIdelePowerClassMap (K := K) n S T).ker =
      supportedIdelePowerLocalUnitSubgroup (K := K) n S T := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    rw [supportedIdelePowerLocalUnitSubgroup,
      Subgroup.mem_comap,
      mem_idelePowerLocalUnitSubgroup_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro w
      have hw := congrArg (fun q => q.1 w) ha
      rw [Prod.fst_one, Pi.one_apply] at hw
      exact (QuotientGroup.eq_one_iff _).mp hw
    · intro v hv
      let vS : ↥S := ⟨v, hv⟩
      have hvq := congrArg (fun q => q.2 vS) ha
      rw [Prod.snd_one, Pi.one_apply] at hvq
      exact (QuotientGroup.eq_one_iff _).mp hvq
    · intro v hv
      have hv' :
          v ∉ (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
        simpa using hv
      exact
        (IdeleGroup.mem_supportedAt_iff
          (K := K)
          (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) a.1).mp
            a.2 v hv'
  · intro ha
    rw [supportedIdelePowerLocalUnitSubgroup,
      Subgroup.mem_comap,
      mem_idelePowerLocalUnitSubgroup_iff] at ha
    apply Prod.ext
    · funext w
      exact (QuotientGroup.eq_one_iff _).mpr (ha.1 w)
    · funext v
      exact (QuotientGroup.eq_one_iff _).mpr
        (ha.2.1 v.1 v.2)

theorem supportedIdelePowerClassMap_surjective
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (supportedIdelePowerClassMap (K := K) n S T) := by
  intro q
  choose aInf hInf using fun w : InfinitePlace K =>
    QuotientGroup.mk_surjective (q.1 w)
  choose aS hS using fun v : ↥S =>
    QuotientGroup.mk_surjective (q.2 v)
  let alpha : IdeleGroup K :=
    (ContinuousMulEquiv.piUnits.symm aInf,
      IdeleGroup.finiteIdeleOfFinset S aS)
  have hAlpha :
      alpha ∈
        IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
    rw [IdeleGroup.mem_supportedAt_iff]
    intro v hv
    have hvS : v ∉ S := by
      intro hvS
      apply hv
      exact Or.inl hvS
    change
      IdeleGroup.finiteIdeleOfFinset S aS v ∈
        (v.adicCompletionIntegers K).units
    rw [IdeleGroup.finiteIdeleOfFinset_apply_notMem S aS v hvS]
    exact Subgroup.one_mem _
  refine ⟨⟨alpha, hAlpha⟩, ?_⟩
  apply Prod.ext
  · funext w
    calc
      QuotientGroup.mk'
          (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range
          (IdeleGroup.infiniteComponent w alpha) =
          QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range
            (aInf w) := by
        apply congrArg
        change
          ContinuousMulEquiv.piUnits
              (ContinuousMulEquiv.piUnits.symm aInf) w =
            aInf w
        exact congrFun
          (ContinuousMulEquiv.piUnits.apply_symm_apply aInf) w
      _ = q.1 w := hInf w
  · funext v
    calc
      QuotientGroup.mk'
          (powMonoidHom (n : ℕ) :
            (v.1.adicCompletion K)ˣ →*
              (v.1.adicCompletion K)ˣ).range
          (IdeleGroup.finiteComponent v.1 alpha) =
          QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range
            (aS v) := by
        apply congrArg
        exact IdeleGroup.finiteIdeleOfFinset_apply_mem S aS v
      _ = q.2 v := hS v

noncomputable def supportedIdeleQuotientEquivLocalPowerClasses
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⧸
        supportedIdelePowerLocalUnitSubgroup (K := K) n S T ≃*
      ((
        ∀ w : InfinitePlace K,
          w.Completionˣ ⧸
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range) ×
        (∀ v : ↥S,
          (v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)) :=
  quotientEquivOfSurjectiveWithKernel
    (H :=
      ((
        ∀ w : InfinitePlace K,
          w.Completionˣ ⧸
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range) ×
        (∀ v : ↥S,
          (v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)))
    (supportedIdelePowerClassMap (K := K) n S T)
    (supportedIdelePowerLocalUnitSubgroup (K := K) n S T)
    (supportedIdelePowerClassMap_surjective (K := K) n S T)
    (supportedIdelePowerClassMap_ker (K := K) n S T)

theorem card_supportedIdeleQuotient_eq_localPowerClasses
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) =
      Nat.card
        ((
          ∀ w : InfinitePlace K,
            w.Completionˣ ⧸
              (powMonoidHom (n : ℕ) :
                w.Completionˣ →* w.Completionˣ).range) ×
          (∀ v : ↥S,
            (v.1.adicCompletion K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (v.1.adicCompletion K)ˣ →*
                  (v.1.adicCompletion K)ˣ).range)) :=
  Nat.card_congr
    (supportedIdeleQuotientEquivLocalPowerClasses
      (K := K) n S T).toEquiv

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.FiniteAbelianSubextension
section
noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory

universe u

section GroupOnly

variable {G : Type u} [Group G] [TopologicalSpace G]

structure FiniteAbelianSubextension (K : ClosedSubgroup G) where

  toFiniteGaloisExtension : FiniteGaloisSubextension K

  commutative : IsMulCommutative toFiniteGaloisExtension.extensionQuotient

namespace FiniteAbelianSubextension

variable {K : ClosedSubgroup G}

abbrev field (L : FiniteAbelianSubextension K) : ClosedSubgroup G :=
  L.toFiniteGaloisExtension.field

abbrev below (L : FiniteAbelianSubextension K) :
    L.field.toSubgroup ≤ K.toSubgroup :=
  L.toFiniteGaloisExtension.below

abbrev normal (L : FiniteAbelianSubextension K) :
    (extensionSubgroup K L.field L.below).Normal :=
  L.toFiniteGaloisExtension.normal

abbrev finite (L : FiniteAbelianSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  L.toFiniteGaloisExtension.finite

abbrev extensionQuotient (L : FiniteAbelianSubextension K) : Type u :=
  L.toFiniteGaloisExtension.extensionQuotient

instance extensionQuotient_commGroup (L : FiniteAbelianSubextension K) :
    CommGroup L.extensionQuotient := by
  unfold extensionQuotient
  letI : IsMulCommutative
      L.toFiniteGaloisExtension.extensionQuotient := L.commutative
  exact
    { (inferInstance :
        Group L.toFiniteGaloisExtension.extensionQuotient) with
      mul_comm := L.commutative.is_comm.comm }

instance extensionQuotient_finite (L : FiniteAbelianSubextension K) :
    Finite L.extensionQuotient := by
  unfold extensionQuotient
  infer_instance

def extensionQuotientMulEquiv (L : FiniteAbelianSubextension K) :
    L.extensionQuotient ≃*
      (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  L.toFiniteGaloisExtension.extensionQuotientMulEquiv

def extensionQuotientMk (L : FiniteAbelianSubextension K) :
    K.toSubgroup →* L.extensionQuotient :=
  L.toFiniteGaloisExtension.extensionQuotientMk

@[simp]
theorem extensionQuotientMk_apply (L : FiniteAbelianSubextension K)
    (k : K.toSubgroup) :
    L.extensionQuotientMulEquiv (L.extensionQuotientMk k) =
      (QuotientGroup.mk k :
        K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  L.toFiniteGaloisExtension.extensionQuotientMk_apply k

protected theorem extensionQuotient_inductionOn
    (L : FiniteAbelianSubextension K)
    {motive : L.extensionQuotient → Prop} (q : L.extensionQuotient)
    (mk : ∀ k : K.toSubgroup, motive (L.extensionQuotientMk k)) :
    motive q := by
  exact L.toFiniteGaloisExtension.extensionQuotient_inductionOn q mk

theorem ext {L₁ L₂ : FiniteAbelianSubextension K}
    (h : L₁.field = L₂.field) : L₁ = L₂ := by
  cases L₁ with
  | mk L₁ h₁ =>
      cases L₂ with
      | mk L₂ h₂ =>
          cases L₁ with
          | mk F₁ b₁ n₁ f₁ =>
              cases L₂ with
              | mk F₂ b₂ n₂ f₂ =>
                  dsimp only [field] at h
                  cases h
                  rfl

instance : PartialOrder (FiniteAbelianSubextension K) where
  le L₁ L₂ := L₂.field.toSubgroup ≤ L₁.field.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm L₁ L₂ h₁₂ h₂₁ := by
    apply ext
    apply ClosedSubgroup.ext
    have hs : L₁.field.toSubgroup = L₂.field.toSubgroup :=
      le_antisymm h₂₁ h₁₂
    exact congrArg (fun H : Subgroup G => H.carrier) hs

theorem le_iff (L₁ L₂ : FiniteAbelianSubextension K) :
    L₁ ≤ L₂ ↔ L₂.field.toSubgroup ≤ L₁.field.toSubgroup :=
  Iff.rfl

def baseChange (M : FiniteAbelianSubextension K)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    FiniteAbelianSubextension L where
  toFiniteGaloisExtension :=
    M.toFiniteGaloisExtension.baseChange L hLK
  commutative := by
    let P :=
      M.toFiniteGaloisExtension.baseChange L hLK
    let :
        (extensionSubgroup K M.field M.below).Normal :=
      M.normal
    let :
        (extensionSubgroup L P.field P.below).Normal :=
      P.normal
    refine ⟨⟨?_⟩⟩
    intro x y
    refine P.extensionQuotient_inductionOn
      (motive := fun x => x * y = y * x) x ?_
    intro a
    refine P.extensionQuotient_inductionOn
      (motive := fun y =>
        P.extensionQuotientMk a * y =
          y * P.extensionQuotientMk a) y ?_
    intro b
    apply P.extensionQuotientMulEquiv.injective
    simp only [map_mul, P.extensionQuotientMk_apply]
    apply QuotientGroup.eq.mpr
    apply (mem_extensionSubgroup_iff L P.field P.below _).2
    constructor
    · exact ((a * b)⁻¹ * (b * a)).property
    · let aK : K.toSubgroup :=
        Subgroup.inclusion hLK a
      let bK : K.toSubgroup :=
        Subgroup.inclusion hLK b
      have hcomm :=
        M.commutative.is_comm.comm
          (M.extensionQuotientMk aK)
          (M.extensionQuotientMk bK)
      have hcommRaw :=
        congrArg M.extensionQuotientMulEquiv hcomm
      simp only [map_mul, M.extensionQuotientMk_apply] at hcommRaw
      exact
        (mem_extensionSubgroup_iff
          K M.field M.below _).1
          (QuotientGroup.eq.mp hcommRaw)

def compositum (L₁ L₂ : FiniteAbelianSubextension K) :
    FiniteAbelianSubextension K where
  toFiniteGaloisExtension :=
    L₁.toFiniteGaloisExtension.compositum L₂.toFiniteGaloisExtension
  commutative := by
    let P := L₁.toFiniteGaloisExtension.compositum
      L₂.toFiniteGaloisExtension
    let : (extensionSubgroup K L₁.field L₁.below).Normal := L₁.normal
    let : (extensionSubgroup K L₂.field L₂.below).Normal := L₂.normal
    let : (extensionSubgroup K P.field P.below).Normal := P.normal
    refine ⟨⟨?_⟩⟩
    intro x y
    refine P.extensionQuotient_inductionOn
      (motive := fun x => x * y = y * x) x ?_
    intro a
    refine P.extensionQuotient_inductionOn
      (motive := fun y => P.extensionQuotientMk a * y =
        y * P.extensionQuotientMk a) y ?_
    intro b
    apply P.extensionQuotientMulEquiv.injective
    simp only [map_mul, P.extensionQuotientMk_apply]
    apply QuotientGroup.eq.mpr
    apply (mem_extensionSubgroup_iff K P.field P.below _).2
    constructor
    · have hcomm := L₁.commutative.is_comm.comm
          (L₁.extensionQuotientMk a) (L₁.extensionQuotientMk b)
      have hcommRaw := congrArg L₁.extensionQuotientMulEquiv hcomm
      simp only [map_mul, L₁.extensionQuotientMk_apply] at hcommRaw
      exact (mem_extensionSubgroup_iff K L₁.field L₁.below _).1
        (QuotientGroup.eq.mp hcommRaw)
    · have hcomm := L₂.commutative.is_comm.comm
          (L₂.extensionQuotientMk a) (L₂.extensionQuotientMk b)
      have hcommRaw := congrArg L₂.extensionQuotientMulEquiv hcomm
      simp only [map_mul, L₂.extensionQuotientMk_apply] at hcommRaw
      exact (mem_extensionSubgroup_iff K L₂.field L₂.below _).1
        (QuotientGroup.eq.mp hcommRaw)

theorem le_compositum_left (L₁ L₂ : FiniteAbelianSubextension K) :
    L₁ ≤ L₁.compositum L₂ :=
  by
    change (L₁.field.toSubgroup ⊓ L₂.field.toSubgroup) ≤
      L₁.field.toSubgroup
    exact inf_le_left

theorem le_compositum_right (L₁ L₂ : FiniteAbelianSubextension K) :
    L₂ ≤ L₁.compositum L₂ :=
  by
    change (L₁.field.toSubgroup ⊓ L₂.field.toSubgroup) ≤
      L₂.field.toSubgroup
    exact inf_le_right

theorem compositum_le {L₁ L₂ P : FiniteAbelianSubextension K}
    (h₁ : L₁ ≤ P) (h₂ : L₂ ≤ P) :
    L₁.compositum L₂ ≤ P :=
  fun _ hp => ⟨h₁ hp, h₂ hp⟩

section Intersection

variable [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in

theorem field_le_normalizer (L₁ L₂ : FiniteAbelianSubextension K) :
    L₁.field.toSubgroup ≤ Subgroup.normalizer L₂.field.toSubgroup := by
  have hnormal :
      (L₂.field.toSubgroup.subgroupOf K.toSubgroup).Normal := by
    exact L₂.normal
  let : (L₂.field.toSubgroup.subgroupOf K.toSubgroup).Normal := hnormal
  exact L₁.below.trans
    (Subgroup.le_normalizer_of_normal_subgroupOf L₂.below)

def intersectionField (L₁ L₂ : FiniteAbelianSubextension K) :
    ClosedSubgroup G where
  toSubgroup := L₁.field.toSubgroup ⊔ L₂.field.toSubgroup
  isClosed' := by
    change IsClosed
      ((↑(L₁.field.toSubgroup ⊔ L₂.field.toSubgroup) : Set G))
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _
      (field_le_normalizer L₁ L₂)]
    exact L₂.field.isClosed'.mul_left_of_isCompact
      L₁.field.isClosed'.isCompact

theorem intersectionField_below (L₁ L₂ : FiniteAbelianSubextension K) :
    (intersectionField L₁ L₂).toSubgroup ≤ K.toSubgroup :=
  sup_le L₁.below L₂.below

theorem extensionSubgroup_intersectionField (L₁ L₂ :
    FiniteAbelianSubextension K) :
    extensionSubgroup K (intersectionField L₁ L₂)
        (intersectionField_below L₁ L₂) =
      extensionSubgroup K L₁.field L₁.below ⊔
        extensionSubgroup K L₂.field L₂.below := by
  simpa [intersectionField] using
    (Subgroup.subgroupOf_sup L₁.below L₂.below)

def intersectionGalois (L₁ L₂ : FiniteAbelianSubextension K) :
    FiniteGaloisSubextension K where
  field := intersectionField L₁ L₂
  below := intersectionField_below L₁ L₂
  normal := by
    rw [extensionSubgroup_intersectionField]
    let : (extensionSubgroup K L₁.field L₁.below).Normal := L₁.normal
    let : (extensionSubgroup K L₂.field L₂.below).Normal := L₂.normal
    exact Subgroup.sup_normal _ _
  finite := by
    rw [extensionSubgroup_intersectionField]
    let : (extensionSubgroup K L₁.field L₁.below).FiniteIndex :=
      @Subgroup.finiteIndex_of_finite_quotient K.toSubgroup _
        (extensionSubgroup K L₁.field L₁.below) L₁.finite
    let : (extensionSubgroup K L₁.field L₁.below ⊔
        extensionSubgroup K L₂.field L₂.below).FiniteIndex :=
      Subgroup.finiteIndex_of_le le_sup_left
    exact Subgroup.finite_quotient_of_finiteIndex

def intersection (L₁ L₂ : FiniteAbelianSubextension K) :
    FiniteAbelianSubextension K where
  toFiniteGaloisExtension := intersectionGalois L₁ L₂
  commutative := by
    let P := intersectionGalois L₁ L₂
    let : (extensionSubgroup K L₁.field L₁.below).Normal := L₁.normal
    let : (extensionSubgroup K L₂.field L₂.below).Normal := L₂.normal
    let : (extensionSubgroup K P.field P.below).Normal := P.normal
    refine ⟨⟨?_⟩⟩
    intro x y
    refine P.extensionQuotient_inductionOn
      (motive := fun x => x * y = y * x) x ?_
    intro a
    refine P.extensionQuotient_inductionOn
      (motive := fun y => P.extensionQuotientMk a * y =
        y * P.extensionQuotientMk a) y ?_
    intro b
    apply P.extensionQuotientMulEquiv.injective
    simp only [map_mul, P.extensionQuotientMk_apply]
    apply QuotientGroup.eq.mpr
    change (a * b)⁻¹ * (b * a) ∈
      extensionSubgroup K (intersectionField L₁ L₂)
        (intersectionField_below L₁ L₂)
    rw [extensionSubgroup_intersectionField]
    have hcomm := L₁.commutative.is_comm.comm
      (L₁.extensionQuotientMk a) (L₁.extensionQuotientMk b)
    have hcommRaw := congrArg L₁.extensionQuotientMulEquiv hcomm
    simp only [map_mul, L₁.extensionQuotientMk_apply] at hcommRaw
    have hin : (a * b)⁻¹ * (b * a) ∈
        extensionSubgroup K L₁.field L₁.below :=
      QuotientGroup.eq.mp hcommRaw
    exact (show extensionSubgroup K L₁.field L₁.below ≤
      extensionSubgroup K L₁.field L₁.below ⊔
        extensionSubgroup K L₂.field L₂.below from le_sup_left) hin

theorem intersection_le_left (L₁ L₂ : FiniteAbelianSubextension K) :
    L₁.intersection L₂ ≤ L₁ := by
  change L₁.field.toSubgroup ≤
    L₁.field.toSubgroup ⊔ L₂.field.toSubgroup
  exact le_sup_left

theorem intersection_le_right (L₁ L₂ : FiniteAbelianSubextension K) :
    L₁.intersection L₂ ≤ L₂ := by
  change L₂.field.toSubgroup ≤
    L₁.field.toSubgroup ⊔ L₂.field.toSubgroup
  exact le_sup_right

theorem le_intersection {P L₁ L₂ : FiniteAbelianSubextension K}
    (h₁ : P ≤ L₁) (h₂ : P ≤ L₂) :
    P ≤ L₁.intersection L₂ := by
  change L₁.field.toSubgroup ⊔ L₂.field.toSubgroup ≤
    P.field.toSubgroup
  exact sup_le h₁ h₂

end Intersection

end FiniteAbelianSubextension

end GroupOnly

section Representation

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbelianSubextension

variable {K : ClosedSubgroup G}

def normSubgroup (A : Rep ℤ G) (L : FiniteAbelianSubextension K) :
    AddSubgroup (ambientFixedAddSubgroup A K) := by
  letI : Finite (K.toSubgroup ⧸
      extensionSubgroup K L.field L.below) := L.finite
  exact finiteNormSubgroup A K L.field L.below

theorem normSubgroup_antitone (A : Rep ℤ G)
    {L₁ L₂ : FiniteAbelianSubextension K} (h : L₁ ≤ L₂) :
    normSubgroup A L₂ ≤ normSubgroup A L₁ := by
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K L₂.field L₂.below) := L₂.finite
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K L₁.field L₁.below) := L₁.finite
  let hL₂L₁finite : Finite (L₁.field.toSubgroup ⧸
      extensionSubgroup L₁.field L₂.field h) :=
    FiniteGaloisSubextension.finite_extension_over_intermediate
      L₂.below L₁.below h
  let T : DegreeData.FiniteTower G := {
    top := L₂.field
    middle := L₁.field
    base := K
    top_le_middle := h
    middle_le_base := L₁.below
    finiteTopQuotient := by
      change Finite (L₁.field.toSubgroup ⧸
        extensionSubgroup L₁.field L₂.field h)
      exact hL₂L₁finite
    finiteBaseQuotient := L₁.finite }
  change finiteNormSubgroup A K L₂.field L₂.below ≤
    finiteNormSubgroup A K L₁.field L₁.below
  rintro _ ⟨a, rfl⟩
  refine ⟨relativeNorm A L₁.field L₂.field h a, ?_⟩
  exact T.norm_trans_apply A a

theorem normSubgroup_compositum_le_inf (A : Rep ℤ G)
    (L₁ L₂ : FiniteAbelianSubextension K) :
    normSubgroup A (L₁.compositum L₂) ≤
      normSubgroup A L₁ ⊓ normSubgroup A L₂ := by
  intro x hx
  exact ⟨normSubgroup_antitone A (le_compositum_left L₁ L₂) hx,
    normSubgroup_antitone A (le_compositum_right L₁ L₂) hx⟩

theorem sup_normSubgroup_le_intersection
    [IsTopologicalGroup G] [CompactSpace G]
    (A : Rep ℤ G) (L₁ L₂ : FiniteAbelianSubextension K) :
    normSubgroup A L₁ ⊔ normSubgroup A L₂ ≤
      normSubgroup A (L₁.intersection L₂) := by
  apply sup_le
  · exact normSubgroup_antitone A (intersection_le_left L₁ L₂)
  · exact normSubgroup_antitone A (intersection_le_right L₁ L₂)

end FiniteAbelianSubextension

end Representation

end ClassFormation
end
end


-- ClassFieldTheory.KummerTheory.Concrete.CyclotomicPrimeBaseChange
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace KummerTheory

universe u

variable
    (K L : Type u)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

theorem cyclotomicField_finrank_le_totient
    (F : Type*) [Field F] [CharZero F]
    (m : ℕ) (hm : 0 < m) :
    Module.finrank F (CyclotomicField m F) ≤
      Nat.totient m := by
  let : NeZero m := ⟨hm.ne'⟩
  let C := CyclotomicField m F
  let : IsCyclotomicExtension {m} F C :=
    CyclotomicField.isCyclotomicExtension m F
  let : FiniteDimensional F C :=
    IsCyclotomicExtension.finiteDimensional {m} F C
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension m F).exists_isPrimitiveRoot
      (Set.mem_singleton m) hm.ne'
  have hgen : Algebra.adjoin F ({ζ} : Set C) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have htop :
      IntermediateField.adjoin F ({ζ} : Set C) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra
      F ({ζ} : Set C) hgen
  have hroot :
      Polynomial.aeval ζ
          (Polynomial.cyclotomic m F) = 0 := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact hζ.isRoot_cyclotomic hm
  have hdegree :
      (minpoly F ζ).natDegree ≤
        (Polynomial.cyclotomic m F).natDegree :=
    Polynomial.natDegree_le_natDegree
      (minpoly.min F ζ
        (Polynomial.cyclotomic.monic m F) hroot)
  calc
    Module.finrank F (CyclotomicField m F) =
        Module.finrank F C := rfl
    _ = Module.finrank F
          (IntermediateField.adjoin F ({ζ} : Set C)) := by
      rw [htop]
      simp
    _ = (minpoly F ζ).natDegree :=
      IntermediateField.adjoin.finrank
        (IsIntegral.of_finite F ζ)
    _ ≤ (Polynomial.cyclotomic m F).natDegree :=
      hdegree
    _ = Nat.totient m :=
      Polynomial.natDegree_cyclotomic m F

abbrev PrimeCyclotomicBase (p : ℕ) :=
  CyclotomicField p K

abbrev PrimeCyclotomicPushout (p : ℕ) :=
  PrimeCyclotomicBase K p ⊗[K] L

noncomputable instance primeCyclotomicBaseFiniteDimensional
    (p : ℕ) [NeZero p] :
    FiniteDimensional K (PrimeCyclotomicBase K p) :=
  IsCyclotomicExtension.finiteDimensional
    {p} K (PrimeCyclotomicBase K p)

noncomputable instance primeCyclotomicBaseIsGalois
    (p : ℕ) [NeZero p] :
    IsGalois K (PrimeCyclotomicBase K p) :=
  IsCyclotomicExtension.isGalois
    {p} K (PrimeCyclotomicBase K p)

noncomputable instance primeCyclotomicBaseNumberField
    (p : ℕ) [NeZero p] :
    NumberField (PrimeCyclotomicBase K p) :=
  NumberField.of_module_finite K
    (PrimeCyclotomicBase K p)

theorem primeCyclotomicBase_finrank_lt
    (p : ℕ) (hp : p.Prime) :
    Module.finrank K (PrimeCyclotomicBase K p) < p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hle :
      Module.finrank K (PrimeCyclotomicBase K p) ≤
        Nat.totient p :=
    cyclotomicField_finrank_le_totient
      K p hp.pos
  rw [Nat.totient_prime hp] at hle
  exact hle.trans_lt (Nat.sub_one_lt hp.ne_zero)

omit [NumberField L] [IsGalois K L] in

theorem primeCyclotomicBase_finrank_coprime
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    (Module.finrank K (PrimeCyclotomicBase K p)).Coprime
      (Module.finrank K L) := by
  rw [hdegree]
  exact
    (Nat.coprime_of_lt_prime
      (ne_of_gt Module.finrank_pos)
      (primeCyclotomicBase_finrank_lt
        (K := K) p hp)
      hp).symm

noncomputable abbrev primeCyclotomicPushoutField
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    Field (PrimeCyclotomicPushout K L p) :=
  (tensorProduct_isField_of_finrank_coprime
    K (PrimeCyclotomicBase K p) L
    (primeCyclotomicBase_finrank_coprime
      (K := K) (L := L) p hp hdegree)).toField

noncomputable abbrev primeCyclotomicPushoutAlgebra
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) := by
  letI : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  exact Algebra.TensorProduct.leftAlgebra

omit [IsGalois K L] in

theorem primeCyclotomicPushout_finrank
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    Module.finrank
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) =
      p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  rw [Module.finrank_baseChange, hdegree]

theorem primeCyclotomicPushout_isGalois
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    IsGalois
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  exact
    tensorProduct_isGalois_of_finrank_coprime
      K (PrimeCyclotomicBase K p) L
      (primeCyclotomicBase_finrank_coprime
        (K := K) (L := L) p hp hdegree)

omit [IsGalois K L] in

theorem primeCyclotomicPushout_numberField
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    NumberField (PrimeCyclotomicPushout K L p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  exact
    NumberField.of_module_finite
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p)

theorem primeCyclotomicBase_primitiveRoots_nonempty
    (p : ℕ) (hp : p.Prime) :
    (primitiveRoots p (PrimeCyclotomicBase K p)).Nonempty := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension p K).exists_isPrimitiveRoot
      (Set.mem_singleton p) hp.ne_zero
  exact ⟨ζ, (mem_primitiveRoots hp.pos).2 hζ⟩

theorem primeCyclotomicPushout_isCyclic
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    letI : IsGalois
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushout_isGalois
        K L p hp hdegree
    IsCyclic
      (PrimeCyclotomicPushout K L p ≃ₐ[
        PrimeCyclotomicBase K p]
        PrimeCyclotomicPushout K L p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  let : IsGalois
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushout_isGalois
      K L p hp hdegree
  let : Fact p.Prime := ⟨hp⟩
  exact
    isCyclic_of_prime_card (p := p) (by
      rw [IsGalois.card_aut_eq_finrank,
        primeCyclotomicPushout_finrank
          K L p hp hdegree])

noncomputable def primeCyclotomicPushoutGalEquivPiZMod
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    letI : IsGalois
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushout_isGalois
        K L p hp hdegree
    (PrimeCyclotomicPushout K L p ≃ₐ[
        PrimeCyclotomicBase K p]
        PrimeCyclotomicPushout K L p) ≃*
      (Fin 1 → Multiplicative (ZMod p)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  letI : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  letI : IsGalois
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushout_isGalois
      K L p hp hdegree
  let G :=
    PrimeCyclotomicPushout K L p ≃ₐ[
      PrimeCyclotomicBase K p]
      PrimeCyclotomicPushout K L p
  letI : IsCyclic G :=
    primeCyclotomicPushout_isCyclic
      K L p hp hdegree
  have hcardG : Nat.card G = p := by
    dsimp only [G]
    rw [IsGalois.card_aut_eq_finrank,
      primeCyclotomicPushout_finrank
        K L p hp hdegree]
  exact
    (hcardG ▸ (zmodCyclicMulEquiv
      (inferInstance : IsCyclic G)).symm).trans
      (MulEquiv.piUnique
        (fun _ : Fin 1 => Multiplicative (ZMod p))).symm

end KummerTheory
end
end

