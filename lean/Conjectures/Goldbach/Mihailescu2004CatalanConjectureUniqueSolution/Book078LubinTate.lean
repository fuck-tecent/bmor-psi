import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book074Kummer
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book076AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book077AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.Core
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

noncomputable local instance (priority := 50) instanceCore1PadicCompletedMultiplicativeWittUniformSpace :
    CatalanProofSupport.instanceType (@padicCompletedMultiplicativeWittUniformSpace) := @padicCompletedMultiplicativeWittUniformSpace


noncomputable local instance instanceCore2PadicCompletedMultiplicativeTargetWithIdeal :
    CatalanProofSupport.instanceType (@padicCompletedMultiplicativeTargetWithIdeal) := @padicCompletedMultiplicativeTargetWithIdeal

noncomputable local instance instanceCore3PadicCompletedMultiplicativeTargetCompleteSpace :
    CatalanProofSupport.instanceType (@padicCompletedMultiplicativeTargetCompleteSpace) := @padicCompletedMultiplicativeTargetCompleteSpace

noncomputable local instance instanceCore4PadicCompletedMultiplicativeTargetT2Space :
    CatalanProofSupport.instanceType (@padicCompletedMultiplicativeTargetT2Space) := @padicCompletedMultiplicativeTargetT2Space


noncomputable def padicChangedUniformizerThetaValue
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedLevelPowerSeriesEval p n
    (padicCompletedMultiplicativePrimitivePoint p n)
    (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
    (padicChangedUniformizerIntertwiner p u)

theorem padicChangedUniformizerThetaValue_hasEval
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    PowerSeries.HasEval (padicChangedUniformizerThetaValue p u n) := by
  exact
    padicCompletedLevelPowerSeriesEval_hasEval p n
      (padicCompletedMultiplicativePrimitivePoint p n)
      (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
      (padicChangedUniformizerIntertwiner p u)
      (padicChangedUniformizerIntertwiner_hasSubst p u)

noncomputable def padicCompletedChangedStandardScalarEndomorphismValue
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedLevelPowerSeriesEval p n x hx
    (padicCompletedChangedStandardScalarEndomorphism p u a)

theorem padicCompletedChangedStandardScalarEndomorphismValue_hasEval
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasEval
      (padicCompletedChangedStandardScalarEndomorphismValue
        p u n x hx a) :=
  padicCompletedLevelPowerSeriesEval_hasEval p n x hx
    (padicCompletedChangedStandardScalarEndomorphism p u a)
    (padicCompletedChangedStandardScalarEndomorphism_hasSubst p u a)

theorem padicCompletedChangedStandardScalarEndomorphismValue_mul
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedChangedStandardScalarEndomorphismValue
        p u n x hx (a * b) =
      padicCompletedChangedStandardScalarEndomorphismValue p u n
        (padicCompletedChangedStandardScalarEndomorphismValue
          p u n x hx b)
        (padicCompletedChangedStandardScalarEndomorphismValue_hasEval
          p u n x hx b) a := by
  rw [padicCompletedChangedStandardScalarEndomorphismValue,
    padicCompletedChangedStandardScalarEndomorphism_mul]
  exact
    padicCompletedLevelPowerSeriesEval_subst p n x hx
      (padicCompletedChangedStandardScalarEndomorphism p u b)
      (padicCompletedChangedStandardScalarEndomorphism p u a)
      (padicCompletedChangedStandardScalarEndomorphism_hasSubst p u b)
      (padicCompletedChangedStandardScalarEndomorphismValue_hasEval
        p u n x hx b)

@[simp]
theorem padicCompletedChangedStandardScalarEndomorphismValue_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedChangedStandardScalarEndomorphismValue
        p u n x hx 1 =
      x := by
  rw [padicCompletedChangedStandardScalarEndomorphismValue,
    padicCompletedChangedStandardScalarEndomorphism_one,
    padicCompletedLevelPowerSeriesEval_X]

theorem
    padicCompletedChangedStandardScalarEndomorphismValue_uniformizer_pow
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) (r : ℕ) :
    padicCompletedChangedStandardScalarEndomorphismValue p u n x hx
        ((standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) ^ r) =
      Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (standardLubinTateChangedUniformizer
            (padicLocalField p)
            (padicIntEquivValuationSubring p (p : ℤ_[p])) u) r) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let πu : (padicLocalField p).valuationSubring :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  change
    padicCompletedChangedStandardScalarEndomorphismValue
        p u n x hx (πu ^ r) =
      Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x
        (standardLubinTatePolynomialIterate
          (padicLocalField p) πu r)
  induction r with
  | zero =>
      rw [pow_zero,
        padicCompletedChangedStandardScalarEndomorphismValue_one,
        standardLubinTatePolynomialIterate_zero,
        Polynomial.eval₂_X]
  | succ r ih =>
      rw [pow_succ',
        padicCompletedChangedStandardScalarEndomorphismValue_mul]
      rw [padicCompletedChangedStandardScalarEndomorphismValue,
        padicCompletedChangedStandardScalarEndomorphism_uniformizer,
        padicCompletedChangedStandardSeries,
        ← standardLubinTatePolynomial_toPowerSeries_eq_series hπ,
        padicCompletedLevelPowerSeriesEval_map_polynomial,
        ih,
        standardLubinTatePolynomialIterate_succ,
        Polynomial.eval₂_comp]

theorem padicChangedUniformizerIntertwiner_endomorphism_evaluation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedLevelPowerSeriesEval p n
        (padicCompletedMultiplicativeScalarEndomorphismValue
          p n x hx a)
        (padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
          p n x hx a)
        (padicChangedUniformizerIntertwiner p u) =
      padicCompletedChangedStandardScalarEndomorphismValue p u n
        (padicCompletedLevelPowerSeriesEval p n x hx
          (padicChangedUniformizerIntertwiner p u))
        (padicCompletedLevelPowerSeriesEval_hasEval p n x hx
          (padicChangedUniformizerIntertwiner p u)
          (padicChangedUniformizerIntertwiner_hasSubst p u))
        a := by
  let M := padicCompletedMultiplicativeScalarEndomorphism p a
  let H := padicChangedUniformizerIntertwiner p u
  let S := padicCompletedChangedStandardScalarEndomorphism p u a
  let xM :=
    padicCompletedMultiplicativeScalarEndomorphismValue p n x hx a
  let xH := padicCompletedLevelPowerSeriesEval p n x hx H
  let hxM : PowerSeries.HasEval xM :=
    padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
      p n x hx a
  let hxH : PowerSeries.HasEval xH :=
    padicCompletedLevelPowerSeriesEval_hasEval p n x hx H
      (padicChangedUniformizerIntertwiner_hasSubst p u)
  calc
    padicCompletedLevelPowerSeriesEval p n xM hxM H =
        padicCompletedLevelPowerSeriesEval p n x hx
          (PowerSeries.subst M H) := by
      exact
        (padicCompletedLevelPowerSeriesEval_subst p n x hx
          M H
          (padicCompletedMultiplicativeScalarEndomorphism_hasSubst p a)
          hxM).symm
    _ =
        padicCompletedLevelPowerSeriesEval p n x hx
          (PowerSeries.subst H S) := by
      rw [padicChangedUniformizerIntertwiner_endomorphism]
    _ =
        padicCompletedLevelPowerSeriesEval p n xH hxH S := by
      exact
        padicCompletedLevelPowerSeriesEval_subst p n x hx
          H S (padicChangedUniformizerIntertwiner_hasSubst p u) hxH

theorem padicChangedUniformizerIntertwiner_changedSeries_evaluation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedLevelPowerSeriesEval p n
        (padicCompletedMultiplicativeScalarEndomorphismValue p n x hx
          (standardLubinTateChangedUniformizer
            (padicLocalField p)
            (padicIntEquivValuationSubring p (p : ℤ_[p])) u))
        (padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
          p n x hx
          (standardLubinTateChangedUniformizer
            (padicLocalField p)
            (padicIntEquivValuationSubring p (p : ℤ_[p])) u))
        (padicChangedUniformizerIntertwiner p u) =
      padicCompletedLevelPowerSeriesEval p n
        (padicCompletedLevelPowerSeriesEval p n x hx
          (padicChangedUniformizerIntertwiner p u))
        (padicCompletedLevelPowerSeriesEval_hasEval p n x hx
          (padicChangedUniformizerIntertwiner p u)
          (padicChangedUniformizerIntertwiner_hasSubst p u))
        (padicCompletedChangedStandardSeries p u) := by
  simpa only [
    padicCompletedChangedStandardScalarEndomorphismValue,
    padicCompletedChangedStandardScalarEndomorphism_uniformizer] using
      padicChangedUniformizerIntertwiner_endomorphism_evaluation
        p u
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u)
        n x hx

theorem padicChangedUniformizerIntertwiner_eval_injective
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      padicCompletedLevelPowerSeriesEval p n x hx
          (padicChangedUniformizerIntertwiner p u) =
        padicCompletedLevelPowerSeriesEval p n y hy
          (padicChangedUniformizerIntertwiner p u)) :
    x = y := by
  apply
    padicCompletedLevelPowerSeriesEval_injective_of_unitLinearCoefficient
      p n (padicChangedUniformizerIntertwiner p u)
      (padicChangedUniformizerIntertwiner_constantCoeff p u)
      ?_ hx hy hxy
  rw [padicChangedUniformizerIntertwiner_coeff_one]
  exact (padicChangedUniformizerLinearCoefficient p u).isUnit

theorem padicChangedUniformizerIntertwiner_eval_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedLevelPowerSeriesEval p n
        0 PowerSeries.HasEval.zero
        (padicChangedUniformizerIntertwiner p u) =
      0 := by
  obtain ⟨B, hB⟩ :
      (PowerSeries.X :
          PowerSeries (padicCompletedUnramifiedWittRing p)) ∣
        padicChangedUniformizerIntertwiner p u := by
    rw [PowerSeries.X_dvd_iff]
    exact padicChangedUniformizerIntertwiner_constantCoeff p u
  rw [hB, map_mul,
    padicCompletedLevelPowerSeriesEval_X, zero_mul]

theorem padicChangedUniformizerThetaValue_iterate_succ_eq_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicChangedUniformizerThetaValue p u n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (standardLubinTateChangedUniformizer
            (padicLocalField p)
            (padicIntEquivValuationSubring p (p : ℤ_[p])) u)
          (n + 1)) =
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu : (padicLocalField p).valuationSubring :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  change
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicChangedUniformizerThetaValue p u n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p) πu (n + 1)) =
      0
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  let xChanged :=
    padicCompletedMultiplicativeScalarEndomorphismValue
      p n x hx (πu ^ (n + 1))
  let hxChanged : PowerSeries.HasEval xChanged :=
    padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
      p n x hx (πu ^ (n + 1))
  have hbridge :=
    padicChangedUniformizerIntertwiner_endomorphism_evaluation
      p u (πu ^ (n + 1)) n x hx
  have hxChangedZero : xChanged = 0 := by
    change
      padicCompletedMultiplicativeScalarEndomorphismValue p n
          (padicCompletedMultiplicativePrimitivePoint p n)
          (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
          ((standardLubinTateChangedUniformizer
            (padicLocalField p)
            (padicIntEquivValuationSubring p (p : ℤ_[p])) u) ^
              (n + 1)) =
        0
    exact
      padicCompletedMultiplicativePrimitivePoint_changedUniformizer_pow_succ_eq_zero
        p u n
  have hleftZero :
      padicCompletedLevelPowerSeriesEval p n xChanged hxChanged
          (padicChangedUniformizerIntertwiner p u) =
        0 := by
    calc
      _ =
          padicCompletedLevelPowerSeriesEval p n
            0 PowerSeries.HasEval.zero
            (padicChangedUniformizerIntertwiner p u) :=
        padicCompletedLevelPowerSeriesEval_congr_point p n
          hxChanged PowerSeries.HasEval.zero hxChangedZero
          (padicChangedUniformizerIntertwiner p u)
      _ = 0 :=
        padicChangedUniformizerIntertwiner_eval_zero p u n
  have hrightZero :
      padicCompletedChangedStandardScalarEndomorphismValue p u n
          (padicChangedUniformizerThetaValue p u n)
          (padicChangedUniformizerThetaValue_hasEval p u n)
          (πu ^ (n + 1)) =
        0 :=
    hbridge.symm.trans hleftZero
  have hpow :
      padicCompletedChangedStandardScalarEndomorphismValue p u n
          (padicChangedUniformizerThetaValue p u n)
          (padicChangedUniformizerThetaValue_hasEval p u n)
          (πu ^ (n + 1)) =
        Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (padicChangedUniformizerThetaValue p u n)
          (standardLubinTatePolynomialIterate
            (padicLocalField p) πu (n + 1)) := by
    simpa only [π, πu] using
      (padicCompletedChangedStandardScalarEndomorphismValue_uniformizer_pow
        p u n
        (padicChangedUniformizerThetaValue p u n)
        (padicChangedUniformizerThetaValue_hasEval p u n)
        (n + 1))
  exact hpow.symm.trans hrightZero

theorem padicChangedUniformizerThetaValue_iterate_ne_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicChangedUniformizerThetaValue p u n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (standardLubinTateChangedUniformizer
            (padicLocalField p)
            (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n) ≠
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu : (padicLocalField p).valuationSubring :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  change
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicChangedUniformizerThetaValue p u n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p) πu n) ≠
      0
  intro hzero
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  let xChanged :=
    padicCompletedMultiplicativeScalarEndomorphismValue
      p n x hx (πu ^ n)
  let hxChanged : PowerSeries.HasEval xChanged :=
    padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
      p n x hx (πu ^ n)
  have hbridge :=
    padicChangedUniformizerIntertwiner_endomorphism_evaluation
      p u (πu ^ n) n x hx
  have hpow :
      padicCompletedChangedStandardScalarEndomorphismValue p u n
          (padicChangedUniformizerThetaValue p u n)
          (padicChangedUniformizerThetaValue_hasEval p u n)
          (πu ^ n) =
        Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (padicChangedUniformizerThetaValue p u n)
          (standardLubinTatePolynomialIterate
            (padicLocalField p) πu n) := by
    simpa only [π, πu] using
      (padicCompletedChangedStandardScalarEndomorphismValue_uniformizer_pow
        p u n
        (padicChangedUniformizerThetaValue p u n)
        (padicChangedUniformizerThetaValue_hasEval p u n) n)
  have hrightZero :
      padicCompletedChangedStandardScalarEndomorphismValue p u n
          (padicChangedUniformizerThetaValue p u n)
          (padicChangedUniformizerThetaValue_hasEval p u n)
          (πu ^ n) =
        0 :=
    hpow.trans hzero
  have hleftZero :
      padicCompletedLevelPowerSeriesEval p n xChanged hxChanged
          (padicChangedUniformizerIntertwiner p u) =
        0 := by
    exact hbridge.trans hrightZero
  have hxChangedZero : xChanged = 0 := by
    apply padicChangedUniformizerIntertwiner_eval_injective
      p u n hxChanged PowerSeries.HasEval.zero
    exact hleftZero.trans
      (padicChangedUniformizerIntertwiner_eval_zero p u n).symm
  apply
    padicCompletedMultiplicativePrimitivePoint_changedUniformizer_pow_ne_zero
      p u n
  change xChanged = 0
  exact hxChangedZero

theorem padicChangedUniformizerThetaValue_isRoot
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ((standardLubinTatePrimitivePolynomial
        (padicLocalField p)
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map
      (padicCompletedLevelPadicIntegerCoefficientHom p n)).IsRoot
        (padicChangedUniformizerThetaValue p u n) := by
  let F := padicLocalField p
  let πu : (padicLocalField p).valuationSubring :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  let φ := padicCompletedLevelPadicIntegerCoefficientHom p n
  let theta := padicChangedUniformizerThetaValue p u n
  have hfactor :=
    congrArg (Polynomial.eval₂ φ theta)
      (standardLubinTatePolynomialIterate_succ_factor F πu n)
  rw [Polynomial.eval₂_mul,
    padicChangedUniformizerThetaValue_iterate_succ_eq_zero p u n]
      at hfactor
  have hprimitive :
      Polynomial.eval₂ φ theta
          (standardLubinTatePrimitivePolynomial F πu n) =
        0 :=
    (mul_eq_zero.mp hfactor.symm).resolve_left
      (padicChangedUniformizerThetaValue_iterate_ne_zero p u n)
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact hprimitive

theorem padicChangedUniformizerThetaValue_field_isRoot
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ((standardLubinTatePrimitivePolynomialOverField
        (padicLocalField p)
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map
      (algebraMap ℚ_[p] (padicCompletedLevelField p n))).IsRoot
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) := by
  let F := padicLocalField p
  let πu : (padicLocalField p).valuationSubring :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  let Q := standardLubinTatePrimitivePolynomial F πu n
  let theta := padicChangedUniformizerThetaValue p u n
  have hroot := padicChangedUniformizerThetaValue_isRoot p u n
  have hinteger :
      Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          theta Q =
        0 := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_map, F, πu, Q, theta]
      using hroot
  have hcoe := congrArg
    (fun z : (padicCompletedLevelCompleteDVF p n).valuationSubring =>
      (z : padicCompletedLevelField p n)) hinteger
  have hfield :
      Polynomial.eval₂
          (padicCompletedLevelPadicFieldCoefficientHom p n)
          (theta : padicCompletedLevelField p n) Q =
        0 := by
    change
      ((Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          theta Q :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) =
        0 at hcoe
    rw [padicCompletedLevelPadicIntegerPolynomialEval_coe] at hcoe
    exact hcoe
  rw [standardLubinTatePrimitivePolynomialOverField,
    Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_map]
  change
    Polynomial.eval₂
        (padicCompletedLevelPadicFieldCoefficientHom p n)
        (theta : padicCompletedLevelField p n) Q =
      0
  exact hfield

theorem padicChangedUniformizerThetaValue_aeval_levelMinpoly
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    Polynomial.aeval
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)
        (minpoly ℚ_[p] (standardLubinTateLevelPowerBasis hπ n).gen) =
      0 := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  change
    Polynomial.aeval
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)
        (minpoly ℚ_[p] (standardLubinTateLevelPowerBasis hπ n).gen) =
      0
  rw [standardLubinTateLevelPowerBasis_minpoly hπ n,
    Polynomial.aeval_def]
  simpa only [Polynomial.IsRoot, Polynomial.eval_map] using
    padicChangedUniformizerThetaValue_field_isRoot p u n

noncomputable def padicChangedUniformizerLevelEmbedding
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    standardLubinTateLevelField hπ n →ₐ[ℚ_[p]]
      padicCompletedLevelField p n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let theta : padicCompletedLevelField p n :=
    ((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)
  change
    standardLubinTateLevelField hπ n →ₐ[ℚ_[p]]
      padicCompletedLevelField p n
  exact
    (standardLubinTateLevelPowerBasis hπ n).lift theta
      (by
        simpa only [theta] using
          padicChangedUniformizerThetaValue_aeval_levelMinpoly p u n)

@[simp]
theorem padicChangedUniformizerLevelEmbedding_apply_gen
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    padicChangedUniformizerLevelEmbedding p u n
        (standardLubinTateLevelPowerBasis hπ n).gen =
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let theta : padicCompletedLevelField p n :=
    ((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)
  change
    (standardLubinTateLevelPowerBasis hπ n).lift
        theta
        (padicChangedUniformizerThetaValue_aeval_levelMinpoly p u n)
        (standardLubinTateLevelPowerBasis hπ n).gen =
      theta
  exact
    (standardLubinTateLevelPowerBasis hπ n).lift_gen _ _

theorem padicChangedUniformizerIntertwiner_frobenius_evaluation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedLevelPowerSeriesEval p n x hx
        (PowerSeries.map WittVector.frobenius
          (padicChangedUniformizerIntertwiner p u)) =
      padicCompletedLevelPowerSeriesEval p n
        (padicCompletedLevelPowerSeriesEval p n x hx
          (padicCompletedMultiplicativeUnitEndomorphism p u))
        (padicCompletedLevelPowerSeriesEval_hasEval p n x hx
          (padicCompletedMultiplicativeUnitEndomorphism p u)
          (padicCompletedMultiplicativeUnitEndomorphism_hasSubst p u))
        (padicChangedUniformizerIntertwiner p u) := by
  let U := padicCompletedMultiplicativeUnitEndomorphism p u
  let Θ := padicChangedUniformizerIntertwiner p u
  have hseries :
      PowerSeries.map WittVector.frobenius Θ =
        PowerSeries.subst U Θ := by
    simpa only [U, Θ, padicCompletedMultiplicativeUnitEndomorphism] using
      (padicChangedUniformizerIntertwiner_frobenius p u)
  rw [hseries]
  exact
    padicCompletedLevelPowerSeriesEval_subst p n x hx U Θ
      (padicCompletedMultiplicativeUnitEndomorphism_hasSubst p u)
      (padicCompletedLevelPowerSeriesEval_hasEval p n x hx U
        (padicCompletedMultiplicativeUnitEndomorphism_hasSubst p u))

theorem
    padicChangedUniformizerThetaValue_frobeniusCoefficients
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedLevelPowerSeriesEval p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        (PowerSeries.map WittVector.frobenius
          (padicChangedUniformizerIntertwiner p u)) =
      padicCompletedLevelPowerSeriesEval p n
        (padicCompletedMultiplicativePrimitivePointUnitAction p u n)
        (padicCompletedMultiplicativePrimitivePointUnitAction_hasEval p u n)
        (padicChangedUniformizerIntertwiner p u) := by
  simpa only [padicCompletedMultiplicativePrimitivePointUnitAction] using
    padicChangedUniformizerIntertwiner_frobenius_evaluation p u n
      (padicCompletedMultiplicativePrimitivePoint p n)
      (padicCompletedMultiplicativePrimitivePoint_hasEval p n)

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedPrimitiveAction
section
noncomputable section

open scoped Polynomial PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

noncomputable local instance
    padicCompletedActionTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

noncomputable local instance
    padicCompletedActionTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    padicCompletedActionTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

theorem padicCompletedPrimitiveRoot_aeval_standardPrimitivePolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.aeval (padicCompletedPrimitiveRoot p n)
        (standardLubinTatePrimitivePolynomialOverField
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) =
      0 := by
  have hroot := padicCompletedPrimitiveRoot_isRoot p n
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n),
    padicCompletedLevelPadicFieldCoefficientHom] using hroot

noncomputable def padicStandardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    standardLubinTateLevelField hπ n →ₐ[ℚ_[p]]
      padicCompletedLevelField p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact
    (standardLubinTateLevelPowerBasis hπ n).lift
      (padicCompletedPrimitiveRoot p n) (by
        exact (congrArg
          (fun f : Polynomial ℚ_[p] =>
            Polynomial.aeval (padicCompletedPrimitiveRoot p n) f)
          (standardLubinTateLevelPowerBasis_minpoly
            (F := padicLocalField p)
            (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n)).trans
          (padicCompletedPrimitiveRoot_aeval_standardPrimitivePolynomial p n))

@[simp]
theorem padicStandardLevelEmbedding_apply_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    padicStandardLevelEmbedding p n
        (standardLubinTateLevelPowerBasis hπ n).gen =
      padicCompletedPrimitiveRoot p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  simp only [padicStandardLevelEmbedding, PowerBasis.lift_gen]

noncomputable def padicCompletedUnitParameterRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedLevelField p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact
    padicStandardLevelEmbedding p n
      (standardLubinTateUnitParameterLevelRoot
        (padicLocalField p) hπ n a)

@[simp]
theorem padicCompletedUnitParameterRoot_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedUnitParameterRoot p n 1 =
      padicCompletedPrimitiveRoot p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact (congrArg (padicStandardLevelEmbedding p n)
    (standardLubinTateUnitParameterLevelRoot_one (padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n)).trans
    (padicStandardLevelEmbedding_apply_gen p n)

theorem padicCompletedUnitParameterRoot_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (padicCompletedUnitParameterRoot p n) := by
  intro a b hab
  apply
    standardLubinTateUnitParameterLevelRoot_injective
      (padicLocalField p)
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
  exact (padicStandardLevelEmbedding p n).injective hab

theorem padicCompletedUnitParameterRoot_aeval_standardPrimitivePolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    Polynomial.aeval (padicCompletedUnitParameterRoot p n a)
        (standardLubinTatePrimitivePolynomialOverField
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) =
      0 := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  have hlevel :=
    standardLubinTateUnitParameterLevelRoot_aeval_minpoly
      (padicLocalField p) hπ n a
  have hpoly := congrArg
    (fun f : Polynomial ℚ_[p] => Polynomial.aeval
      (standardLubinTateUnitParameterLevelRoot (padicLocalField p) hπ n a) f)
    (standardLubinTateLevelPowerBasis_minpoly
      (F := padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n)
  have hmap := congrArg (padicStandardLevelEmbedding p n) (hpoly.symm.trans hlevel)
  simpa only [map_zero, Polynomial.aeval_algHom_apply,
    padicCompletedUnitParameterRoot] using hmap

theorem padicCompletedUnitParameterRoot_isRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      (padicCompletedUnitParameterRoot p n a) := by
  have hroot :=
    padicCompletedUnitParameterRoot_aeval_standardPrimitivePolynomial
      p n a
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n),
    padicCompletedLevelPadicFieldCoefficientHom] using hroot

private theorem
    padicCompletedStandardScalarEndomorphismValue_congr_point
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) (a : (padicLocalField p).valuationSubring) :
    padicCompletedStandardScalarEndomorphismValue p n x hx a =
      padicCompletedStandardScalarEndomorphismValue p n y hy a := by
  subst y
  rfl

noncomputable def padicCompletedStandardPrimitivePointUnitAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedStandardScalarEndomorphismValue p n
    (padicCompletedPrimitiveRootInteger p n)
    (padicCompletedPrimitiveRootInteger_hasEval p n)
    (u : (padicLocalField p).valuationSubring)

theorem padicCompletedStandardPrimitivePointUnitAction_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.HasEval
      (padicCompletedStandardPrimitivePointUnitAction p n u) :=
  padicCompletedStandardScalarEndomorphismValue_hasEval p n
    (padicCompletedPrimitiveRootInteger p n)
    (padicCompletedPrimitiveRootInteger_hasEval p n)
    (u : (padicLocalField p).valuationSubring)

@[simp]
theorem padicCompletedStandardPrimitivePointUnitAction_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedStandardPrimitivePointUnitAction p n 1 =
      padicCompletedPrimitiveRootInteger p n := by
  simp [padicCompletedStandardPrimitivePointUnitAction]

theorem
    padicCompletedStandardPrimitivePointUnitAction_iterate_succ_eq_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedStandardPrimitivePointUnitAction p n u)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) (n + 1)) =
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let x := padicCompletedPrimitiveRootInteger p n
  let hx := padicCompletedPrimitiveRootInteger_hasEval p n
  let y := padicCompletedStandardPrimitivePointUnitAction p n u
  let hy := padicCompletedStandardPrimitivePointUnitAction_hasEval p n u
  have hkill :
      padicCompletedStandardScalarEndomorphismValue p n x hx
          (π ^ (n + 1)) =
        0 := by
    exact
      (padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
        p n x hx (n + 1)).trans (by
          simpa only [x] using
            padicCompletedPrimitiveRootInteger_iterate_succ_eq_zero p n)
  rw [← padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
    p n y hy (n + 1)]
  calc
    padicCompletedStandardScalarEndomorphismValue p n y hy
        (π ^ (n + 1)) =
      padicCompletedStandardScalarEndomorphismValue p n x hx
        (π ^ (n + 1) *
          (u : (padicLocalField p).valuationSubring)) := by
      simpa only [y,
        padicCompletedStandardPrimitivePointUnitAction] using
        (padicCompletedStandardScalarEndomorphismValue_mul
          p n x hx (π ^ (n + 1))
            (u : (padicLocalField p).valuationSubring)).symm
    _ =
      padicCompletedStandardScalarEndomorphismValue p n x hx
        ((u : (padicLocalField p).valuationSubring) *
          π ^ (n + 1)) := by
      rw [mul_comm]
    _ =
      padicCompletedStandardScalarEndomorphismValue p n
        (padicCompletedStandardScalarEndomorphismValue p n x hx
          (π ^ (n + 1)))
        (padicCompletedStandardScalarEndomorphismValue_hasEval
          p n x hx (π ^ (n + 1)))
        (u : (padicLocalField p).valuationSubring) :=
      padicCompletedStandardScalarEndomorphismValue_mul
        p n x hx (u : (padicLocalField p).valuationSubring)
          (π ^ (n + 1))
    _ =
      padicCompletedStandardScalarEndomorphismValue p n
        0 PowerSeries.HasEval.zero
        (u : (padicLocalField p).valuationSubring) := by
      exact
        padicCompletedStandardScalarEndomorphismValue_congr_point
          p n
          (padicCompletedStandardScalarEndomorphismValue_hasEval
            p n x hx (π ^ (n + 1)))
          PowerSeries.HasEval.zero hkill
          (u : (padicLocalField p).valuationSubring)
    _ = 0 :=
      padicCompletedStandardScalarEndomorphismValue_zero p n
        (u : (padicLocalField p).valuationSubring)

theorem
    padicCompletedStandardPrimitivePointUnitAction_iterate_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedStandardPrimitivePointUnitAction p n u)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) ≠
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let x := padicCompletedPrimitiveRootInteger p n
  let hx := padicCompletedPrimitiveRootInteger_hasEval p n
  let y := padicCompletedStandardPrimitivePointUnitAction p n u
  let hy := padicCompletedStandardPrimitivePointUnitAction_hasEval p n u
  intro hyzero
  have hyEvalZero :
      padicCompletedStandardScalarEndomorphismValue p n y hy (π ^ n) =
        0 := by
    exact
      (padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
        p n y hy n).trans (by
          simpa only [y] using hyzero)
  let z :=
    padicCompletedStandardScalarEndomorphismValue p n x hx (π ^ n)
  let hz : PowerSeries.HasEval z :=
    padicCompletedStandardScalarEndomorphismValue_hasEval
      p n x hx (π ^ n)
  have huzero :
      padicCompletedStandardScalarEndomorphismValue p n z hz
          (u : (padicLocalField p).valuationSubring) =
        0 := by
    calc
      _ =
          padicCompletedStandardScalarEndomorphismValue p n x hx
            ((u : (padicLocalField p).valuationSubring) * π ^ n) := by
        simpa only [z] using
          (padicCompletedStandardScalarEndomorphismValue_mul
            p n x hx (u : (padicLocalField p).valuationSubring)
              (π ^ n)).symm
      _ =
          padicCompletedStandardScalarEndomorphismValue p n x hx
            (π ^ n * (u : (padicLocalField p).valuationSubring)) := by
        rw [mul_comm]
      _ =
          padicCompletedStandardScalarEndomorphismValue p n y hy
            (π ^ n) := by
        simpa only [y,
          padicCompletedStandardPrimitivePointUnitAction] using
          padicCompletedStandardScalarEndomorphismValue_mul
            p n x hx (π ^ n)
              (u : (padicLocalField p).valuationSubring)
      _ = 0 := hyEvalZero
  have hzzero : z = 0 := by
    apply
      padicCompletedStandardScalarEndomorphismValue_unit_injective
        p n u hz PowerSeries.HasEval.zero
    rw [huzero,
      padicCompletedStandardScalarEndomorphismValue_zero]
  apply padicCompletedPrimitiveRootInteger_iterate_ne_zero p n
  rw [← padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
    p n x hx n]
  exact hzzero

theorem padicCompletedStandardPrimitivePointUnitAction_isRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      ((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n) := by
  let F := padicLocalField p
  let π : F.valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let y := padicCompletedStandardPrimitivePointUnitAction p n u
  have hsucc :=
    padicCompletedStandardPrimitivePointUnitAction_iterate_succ_eq_zero
      p n u
  have hn :=
    padicCompletedStandardPrimitivePointUnitAction_iterate_ne_zero
      p n u
  have hfactor :=
    congrArg
      (Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) y)
      (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [hsucc, Polynomial.eval₂_mul] at hfactor
  have hprimitive :
      Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n) y
          (standardLubinTatePrimitivePolynomial F π n) =
        0 :=
    (mul_eq_zero.mp hfactor.symm).resolve_left hn
  have hcoe := congrArg
    (fun z : (padicCompletedLevelCompleteDVF p n).valuationSubring =>
      (z : padicCompletedLevelField p n)) hprimitive
  change
    ((Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) y
        (standardLubinTatePrimitivePolynomial F π n) :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        0 at hcoe
  rw [padicCompletedLevelPadicIntegerPolynomialEval_coe] at hcoe
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    Polynomial.eval_map, Polynomial.eval₂_map,
    padicCompletedLevelPadicFieldCoefficientHom, F, π, y] using hcoe

noncomputable def padicCompletedUnitParameterRootSet
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    (padicCompletedPrimitivePolynomial p n).rootSet
      (padicCompletedLevelField p n) :=
  ⟨padicCompletedUnitParameterRoot p n a,
    Polynomial.mem_rootSet.mpr
      ⟨(padicCompletedPrimitivePolynomial_monic p n).ne_zero,
        by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact padicCompletedUnitParameterRoot_isRoot p n a⟩⟩

theorem padicCompletedUnitParameterRootSet_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (padicCompletedUnitParameterRootSet p n) := by
  intro a b hab
  apply padicCompletedUnitParameterRoot_injective p n
  exact congrArg Subtype.val hab

theorem padicCompletedPrimitiveRootSet_natCard
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card
        ((padicCompletedPrimitivePolynomial p n).rootSet
          (padicCompletedLevelField p n)) =
      (p - 1) * p ^ n := by
  rw [Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree
      (padicCompletedPrimitivePolynomial_separable p n)
      (padicCompletedPrimitivePolynomial_splits p n),
    padicCompletedPrimitivePolynomial_natDegree]

theorem padicStandardUnitParameter_natCard
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (standardLubinTateUnitParameter (padicLocalField p) n) =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [standardLubinTateUnitParameter_natCard, hcard]

theorem padicCompletedUnitParameterRootSet_bijective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Bijective (padicCompletedUnitParameterRootSet p n) := by
  apply
    (Nat.bijective_iff_injective_and_card
      (padicCompletedUnitParameterRootSet p n)).mpr
  exact
    ⟨padicCompletedUnitParameterRootSet_injective p n,
      (padicStandardUnitParameter_natCard p n).trans
        (padicCompletedPrimitiveRootSet_natCard p n).symm⟩

noncomputable def padicStandardLevelUnitParameterPowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    PowerBasis ℚ_[p] (standardLubinTateLevelField hπ n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact
    (standardLubinTateLevelPowerBasis hπ n).map
      (standardLubinTateUnitParameterAlgEquiv
        (padicLocalField p) hπ n a)

@[simp]
theorem padicStandardLevelUnitParameterPowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    (padicStandardLevelUnitParameterPowerBasis p n a).gen =
      standardLubinTateUnitParameterLevelRoot
        (padicLocalField p) hπ n a := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  simp only [padicStandardLevelUnitParameterPowerBasis,
    PowerBasis.map_gen]
  exact standardLubinTateUnitParameterAlgEquiv_apply_gen
    (padicLocalField p)
    (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n a

private theorem padicPolynomialAeval_mem_completedUnramifiedAdjoin
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : padicCompletedLevelField p n) (f : Polynomial ℚ_[p]) :
    Polynomial.aeval x f ∈
      Algebra.adjoin (padicCompletedUnramifiedField p)
        ({x} : Set (padicCompletedLevelField p n)) := by
  let g :=
    f.map (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))
  have hmem :=
    g.aeval_mem_adjoin_singleton (padicCompletedUnramifiedField p) x
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n),
    g]
    using hmem

theorem padicCompletedUnitParameterRoot_mem_adjoin
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a b : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedUnitParameterRoot p n b ∈
      Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedUnitParameterRoot p n a} :
          Set (padicCompletedLevelField p n)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let pb := padicStandardLevelUnitParameterPowerBasis p n a
  let z :=
    standardLubinTateUnitParameterLevelRoot
      (padicLocalField p) hπ n b
  let S : Subalgebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
    Algebra.adjoin (padicCompletedUnramifiedField p)
      ({padicCompletedUnitParameterRoot p n a} :
        Set (padicCompletedLevelField p n))
  obtain ⟨f, hf⟩ := pb.exists_eq_aeval' z
  have hgen :
      padicStandardLevelEmbedding p n pb.gen =
        padicCompletedUnitParameterRoot p n a := by
    rw [padicStandardLevelUnitParameterPowerBasis_gen]
    rfl
  have hzimage :
      padicStandardLevelEmbedding p n z =
        Polynomial.aeval (padicCompletedUnitParameterRoot p n a) f := by
    calc
      padicStandardLevelEmbedding p n z =
          padicStandardLevelEmbedding p n
            (Polynomial.aeval pb.gen f) :=
        congrArg (padicStandardLevelEmbedding p n) hf
      _ = Polynomial.aeval
          (padicStandardLevelEmbedding p n pb.gen) f :=
        (Polynomial.aeval_algHom_apply
          (padicStandardLevelEmbedding p n) pb.gen f).symm
      _ = Polynomial.aeval
          (padicCompletedUnitParameterRoot p n a) f := by
        rw [hgen]
  change padicStandardLevelEmbedding p n z ∈ S
  rw [hzimage]
  exact
    padicPolynomialAeval_mem_completedUnramifiedAdjoin
      p n (padicCompletedUnitParameterRoot p n a) f

theorem padicCompletedPrimitiveRootSet_subset_adjoin_parameter
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    ((padicCompletedPrimitivePolynomial p n).rootSet
        (padicCompletedLevelField p n) :
      Set (padicCompletedLevelField p n)) ⊆
      Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedUnitParameterRoot p n a} :
          Set (padicCompletedLevelField p n)) := by
  intro y hy
  let yroot :
      (padicCompletedPrimitivePolynomial p n).rootSet
        (padicCompletedLevelField p n) :=
    ⟨y, hy⟩
  obtain ⟨b, hb⟩ :=
    (padicCompletedUnitParameterRootSet_bijective p n).surjective yroot
  have hby :
      padicCompletedUnitParameterRoot p n b = y :=
    congrArg Subtype.val hb
  rw [← hby]
  exact padicCompletedUnitParameterRoot_mem_adjoin p n a b

theorem padicCompletedUnitParameterRoot_adjoin_eq_top
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedUnitParameterRoot p n a} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  have hall :
      Algebra.adjoin (padicCompletedUnramifiedField p)
          ((padicCompletedPrimitivePolynomial p n).rootSet
            (padicCompletedLevelField p n) :
            Set (padicCompletedLevelField p n)) ≤
        Algebra.adjoin (padicCompletedUnramifiedField p)
          ({padicCompletedUnitParameterRoot p n a} :
            Set (padicCompletedLevelField p n)) :=
    Algebra.adjoin_le
      (padicCompletedPrimitiveRootSet_subset_adjoin_parameter p n a)
  rw [padicCompletedPrimitivePolynomial_adjoin_rootSet] at hall
  exact top_unique hall

theorem
    padicCompletedStandardPrimitivePointUnitAction_adjoin_eq_top
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({((padicCompletedStandardPrimitivePointUnitAction p n u :
              (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  let y : padicCompletedLevelField p n :=
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n)
  let yroot :
      (padicCompletedPrimitivePolynomial p n).rootSet
        (padicCompletedLevelField p n) :=
    ⟨y, Polynomial.mem_rootSet.mpr
      ⟨(padicCompletedPrimitivePolynomial_monic p n).ne_zero,
        by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact
            padicCompletedStandardPrimitivePointUnitAction_isRoot
              p n u⟩⟩
  obtain ⟨a, ha⟩ :=
    (padicCompletedUnitParameterRootSet_bijective p n).surjective yroot
  have hay :
      padicCompletedUnitParameterRoot p n a = y :=
    congrArg Subtype.val ha
  change
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({y} : Set (padicCompletedLevelField p n)) =
      ⊤
  rw [← hay]
  exact padicCompletedUnitParameterRoot_adjoin_eq_top p n a

theorem padicCompletedPrimitiveRoot_adjoin_eq_top
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedPrimitiveRoot p n} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  simpa using
    (padicCompletedUnitParameterRoot_adjoin_eq_top p n
      (1 : standardLubinTateUnitParameter (padicLocalField p) n))

theorem padicCompletedPrimitiveRoot_minpoly
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    minpoly (padicCompletedUnramifiedField p)
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedPrimitivePolynomial p n := by
  have hroot :
      Polynomial.aeval (padicCompletedPrimitiveRoot p n)
          (padicCompletedPrimitivePolynomial p n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact padicCompletedPrimitiveRoot_isRoot p n
  have hmin :=
    minpoly.eq_of_irreducible
      (padicCompletedPrimitivePolynomial_irreducible p n) hroot
  rw [(padicCompletedPrimitivePolynomial_monic p n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

theorem padicCompletedPrimitiveRoot_isIntegral_over_completedUnramified
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsIntegral (padicCompletedUnramifiedField p)
      (padicCompletedPrimitiveRoot p n) := by
  refine
    ⟨padicCompletedPrimitivePolynomial p n,
      padicCompletedPrimitivePolynomial_monic p n, ?_⟩
  have hroot := padicCompletedPrimitiveRoot_isRoot p n
  simpa [Polynomial.IsRoot, Polynomial.aeval_def,
    Polynomial.eval_map, Polynomial.eval₂_map] using hroot

noncomputable def padicCompletedPrimitivePowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerBasis (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  PowerBasis.ofAdjoinEqTop
    (padicCompletedPrimitiveRoot_isIntegral_over_completedUnramified p n)
    (padicCompletedPrimitiveRoot_adjoin_eq_top p n)

@[simp]
theorem padicCompletedPrimitivePowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePowerBasis p n).gen =
      padicCompletedPrimitiveRoot p n :=
  PowerBasis.ofAdjoinEqTop_gen _ _

theorem padicCompletedUnitParameterRoot_isIntegral
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    IsIntegral (padicCompletedUnramifiedField p)
      (padicCompletedUnitParameterRoot p n a) := by
  refine
    ⟨padicCompletedPrimitivePolynomial p n,
      padicCompletedPrimitivePolynomial_monic p n, ?_⟩
  have hroot := padicCompletedUnitParameterRoot_isRoot p n a
  simpa [Polynomial.IsRoot, Polynomial.aeval_def,
    Polynomial.eval_map, Polynomial.eval₂_map] using hroot

noncomputable def padicCompletedUnitParameterPowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    PowerBasis (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  PowerBasis.ofAdjoinEqTop
    (padicCompletedUnitParameterRoot_isIntegral p n a)
    (padicCompletedUnitParameterRoot_adjoin_eq_top p n a)

@[simp]
theorem padicCompletedUnitParameterPowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    (padicCompletedUnitParameterPowerBasis p n a).gen =
      padicCompletedUnitParameterRoot p n a :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedFrobeniusLift
section
noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

noncomputable abbrev padicCompletedLevelOriginalAlgebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  inferInstance

noncomputable abbrev padicCompletedLevelFrobeniusAlgebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  RingHom.toAlgebra
    ((algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)).comp
      (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom)

theorem padicCompletedLevelFrobeniusAlgebra_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : padicCompletedUnramifiedField p) :
    @algebraMap
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelFrobeniusAlgebra p n) a =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p a) :=
  rfl

theorem padicCompletedPrimitivePolynomial_frobenius
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomial p n).map
        (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom =
      padicCompletedPrimitivePolynomial p n := by
  unfold padicCompletedPrimitivePolynomial
  have hcomp :
      ((padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom).comp
          (algebraMap ℚ_[p] (padicCompletedUnramifiedField p)) =
        algebraMap ℚ_[p] (padicCompletedUnramifiedField p) := by
    apply RingHom.ext
    intro a
    exact (padicCompletedUnramifiedFrobenius p).commutes a
  rw [Polynomial.map_map, hcomp]

theorem padicCompletedUnitParameterRoot_aeval_minpoly_frobenius
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    @Polynomial.aeval
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelFrobeniusAlgebra p n)
        (padicCompletedUnitParameterRoot p n a)
        (minpoly (padicCompletedUnramifiedField p)
          (padicCompletedPrimitiveRoot p n)) =
      0 := by
  rw [padicCompletedPrimitiveRoot_minpoly]
  change Polynomial.eval₂
      ((algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)).comp
        (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom)
      (padicCompletedUnitParameterRoot p n a)
      (padicCompletedPrimitivePolynomial p n) = 0
  rw [← Polynomial.eval₂_map,
    padicCompletedPrimitivePolynomial_frobenius]
  rw [← Polynomial.eval_map]
  exact padicCompletedUnitParameterRoot_isRoot p n a

noncomputable def padicCompletedFrobeniusLiftAlgHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    @AlgHom
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      (padicCompletedLevelField p n)
      _ _ _
      (padicCompletedLevelOriginalAlgebra p n)
      (padicCompletedLevelFrobeniusAlgebra p n) :=
  @PowerBasis.lift
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (padicCompletedUnitParameterRoot p n a) (by
      rw [padicCompletedPrimitivePowerBasis_gen]
      exact
        padicCompletedUnitParameterRoot_aeval_minpoly_frobenius p n a)

@[simp]
theorem padicCompletedFrobeniusLiftAlgHom_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedFrobeniusLiftAlgHom p n a
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedUnitParameterRoot p n a := by
  change padicCompletedFrobeniusLiftAlgHom p n a
      (padicCompletedPrimitivePowerBasis p n).gen = _
  exact @PowerBasis.lift_gen
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (padicCompletedUnitParameterRoot p n a)
    (padicCompletedUnitParameterRoot_aeval_minpoly_frobenius p n a)

noncomputable def padicCompletedFrobeniusLift
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedLevelField p n →+*
      padicCompletedLevelField p n :=
  @AlgHom.toRingHom
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedFrobeniusLiftAlgHom p n a)

@[simp]
theorem padicCompletedFrobeniusLift_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedFrobeniusLift p n a
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) := by
  change padicCompletedFrobeniusLiftAlgHom p n a
      (@algebraMap
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelOriginalAlgebra p n) b) =
    @algebraMap
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      _ _ (padicCompletedLevelFrobeniusAlgebra p n) b
  exact @AlgHom.commutes
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedFrobeniusLiftAlgHom p n a) b

@[simp]
theorem padicCompletedFrobeniusLift_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedFrobeniusLift p n a
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedUnitParameterRoot p n a :=
  padicCompletedFrobeniusLiftAlgHom_primitiveRoot p n a

theorem padicCompletedFrobeniusLift_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    Function.Surjective (padicCompletedFrobeniusLift p n a) := by
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let σ : L →+* L := padicCompletedFrobeniusLift p n a
  let R : Subring L := σ.range
  have hbase (b : E) : algebraMap E L b ∈ R := by
    refine
      ⟨algebraMap E L
        ((padicCompletedUnramifiedFrobenius p).symm b), ?_⟩
    change σ
        (algebraMap E L
          ((padicCompletedUnramifiedFrobenius p).symm b)) =
      algebraMap E L b
    rw [show σ = padicCompletedFrobeniusLift p n a by rfl,
      padicCompletedFrobeniusLift_algebraMap,
      (padicCompletedUnramifiedFrobenius p).apply_symm_apply]
  let S : Subalgebra E L :=
    { R with
      algebraMap_mem' := hbase }
  have hy : padicCompletedUnitParameterRoot p n a ∈ S := by
    refine ⟨padicCompletedPrimitiveRoot p n, ?_⟩
    exact padicCompletedFrobeniusLift_primitiveRoot p n a
  have hle :
      Algebra.adjoin E
          ({padicCompletedUnitParameterRoot p n a} : Set L) ≤
        S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hy
  rw [show Algebra.adjoin E
      ({padicCompletedUnitParameterRoot p n a} : Set L) = ⊤ by
        exact padicCompletedUnitParameterRoot_adjoin_eq_top p n a] at hle
  have hS : S = ⊤ := top_unique hle
  intro z
  have hz : z ∈ S := by rw [hS]; trivial
  exact hz

noncomputable def padicCompletedFrobeniusLiftEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedLevelField p n ≃+*
      padicCompletedLevelField p n :=
  RingEquiv.ofBijective (padicCompletedFrobeniusLift p n a)
    ⟨(padicCompletedFrobeniusLift p n a).injective,
      padicCompletedFrobeniusLift_surjective p n a⟩

@[simp]
theorem padicCompletedFrobeniusLiftEquiv_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedFrobeniusLiftEquiv p n a
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) :=
  padicCompletedFrobeniusLift_algebraMap p n a b

@[simp]
theorem padicCompletedFrobeniusLiftEquiv_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedFrobeniusLiftEquiv p n a
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedUnitParameterRoot p n a :=
  padicCompletedFrobeniusLift_primitiveRoot p n a

theorem
    padicCompletedStandardPrimitivePointUnitAction_aeval_minpoly_frobenius
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    @Polynomial.aeval
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelFrobeniusAlgebra p n)
        (((padicCompletedStandardPrimitivePointUnitAction p n u :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n))
        (minpoly (padicCompletedUnramifiedField p)
          (padicCompletedPrimitiveRoot p n)) =
      0 := by
  rw [padicCompletedPrimitiveRoot_minpoly]
  change Polynomial.eval₂
      ((algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)).comp
        (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom)
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n))
      (padicCompletedPrimitivePolynomial p n) = 0
  rw [← Polynomial.eval₂_map,
    padicCompletedPrimitivePolynomial_frobenius]
  rw [← Polynomial.eval_map]
  exact
    padicCompletedStandardPrimitivePointUnitAction_isRoot p n u

noncomputable def padicCompletedUnitFrobeniusLiftAlgHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    @AlgHom
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      (padicCompletedLevelField p n)
      _ _ _
      (padicCompletedLevelOriginalAlgebra p n)
      (padicCompletedLevelFrobeniusAlgebra p n) :=
  @PowerBasis.lift
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n)) (by
      rw [padicCompletedPrimitivePowerBasis_gen]
      exact
        padicCompletedStandardPrimitivePointUnitAction_aeval_minpoly_frobenius
          p n u)

@[simp]
theorem padicCompletedUnitFrobeniusLiftAlgHom_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusLiftAlgHom p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)) := by
  change padicCompletedUnitFrobeniusLiftAlgHom p n u
      (padicCompletedPrimitivePowerBasis p n).gen = _
  exact @PowerBasis.lift_gen
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n))
    (padicCompletedStandardPrimitivePointUnitAction_aeval_minpoly_frobenius
      p n u)

noncomputable def padicCompletedUnitFrobeniusLift
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedLevelField p n →+*
      padicCompletedLevelField p n :=
  @AlgHom.toRingHom
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedUnitFrobeniusLiftAlgHom p n u)

@[simp]
theorem padicCompletedUnitFrobeniusLift_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedUnitFrobeniusLift p n u
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) := by
  change padicCompletedUnitFrobeniusLiftAlgHom p n u
      (@algebraMap
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelOriginalAlgebra p n) b) =
    @algebraMap
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      _ _ (padicCompletedLevelFrobeniusAlgebra p n) b
  exact @AlgHom.commutes
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedUnitFrobeniusLiftAlgHom p n u) b

@[simp]
theorem padicCompletedUnitFrobeniusLift_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusLift p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)) :=
  padicCompletedUnitFrobeniusLiftAlgHom_primitiveRoot p n u

theorem padicCompletedUnitFrobeniusLift_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Function.Surjective (padicCompletedUnitFrobeniusLift p n u) := by
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let y : L :=
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) : L)
  let σ : L →+* L := padicCompletedUnitFrobeniusLift p n u
  let R : Subring L := σ.range
  have hbase (b : E) : algebraMap E L b ∈ R := by
    refine
      ⟨algebraMap E L
        ((padicCompletedUnramifiedFrobenius p).symm b), ?_⟩
    change σ
        (algebraMap E L
          ((padicCompletedUnramifiedFrobenius p).symm b)) =
      algebraMap E L b
    rw [show σ = padicCompletedUnitFrobeniusLift p n u by rfl,
      padicCompletedUnitFrobeniusLift_algebraMap,
      (padicCompletedUnramifiedFrobenius p).apply_symm_apply]
  let S : Subalgebra E L :=
    { R with
      algebraMap_mem' := hbase }
  have hy : y ∈ S := by
    refine ⟨padicCompletedPrimitiveRoot p n, ?_⟩
    exact padicCompletedUnitFrobeniusLift_primitiveRoot p n u
  have hle : Algebra.adjoin E ({y} : Set L) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hy
  rw [show Algebra.adjoin E ({y} : Set L) = ⊤ by
        simpa only [E, L, y] using
          padicCompletedStandardPrimitivePointUnitAction_adjoin_eq_top
            p n u] at hle
  have hS : S = ⊤ := top_unique hle
  intro z
  have hz : z ∈ S := by rw [hS]; trivial
  exact hz

noncomputable def padicCompletedUnitFrobeniusLiftEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedLevelField p n ≃+*
      padicCompletedLevelField p n :=
  RingEquiv.ofBijective (padicCompletedUnitFrobeniusLift p n u)
    ⟨(padicCompletedUnitFrobeniusLift p n u).injective,
      padicCompletedUnitFrobeniusLift_surjective p n u⟩

@[simp]
theorem padicCompletedUnitFrobeniusLiftEquiv_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) :=
  padicCompletedUnitFrobeniusLift_algebraMap p n u b

@[simp]
theorem padicCompletedUnitFrobeniusLiftEquiv_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)) :=
  padicCompletedUnitFrobeniusLift_primitiveRoot p n u

end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlock
section
open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in

theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
    (w₀ : HeightOneSpectrum (𝓞 K))
    (τ : L ≃ₐ[K] L)
    (x : relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    letI :=
      chosenFinitePlaceInducedIntegerUnitsAction
        (K := K) (L := L) w₀
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
        (K := K) (L := L) w₀ (τ • x) =
      τ •
        (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
          (K := K) (L := L) w₀ x) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let :=
    chosenFinitePlaceInducedIntegerUnitsAction
      (K := K) (L := L) w₀
  let :=
    chosenFinitePlaceLocalPlaceBlockAction
      (K := K) (L := L) w₀
  apply
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_injective
      (K := K) (L := L) w₀
  calc
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
          (K := K) (L := L) w₀
          (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
            (K := K) (L := L) w₀
            ((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
              (K := K) (L := L) w₀).smul τ x)) =
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) w₀
          (chosenFinitePlaceExtension (L := L) w₀)
          (((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
              (K := K) (L := L) w₀).smul τ x :
              relativeLocalTensorDecompositionIntegralUnitSubgroup
                (K := K) (L := L) w₀) :
            (w₀.adicCompletion K ⊗[K] L)ˣ) :=
      chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_equiv_apply
        (K := K) (L := L) w₀
        ((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
          (K := K) (L := L) w₀).smul τ x)
    _ =
        (chosenFinitePlaceLocalPlaceBlockAction
          (K := K) (L := L) w₀).smul τ
          (finitePlaceTensorUnitsEquivLocalPlaceBlock
            (K := K) (L := L) w₀
            (chosenFinitePlaceExtension (L := L) w₀)
            (x : (w₀.adicCompletion K ⊗[K] L)ˣ)) :=
      finitePlaceTensorUnitsEquivLocalPlaceBlock_restricted_smul
        (K := K) (L := L) w₀ τ x
    _ =
        (chosenFinitePlaceLocalPlaceBlockAction
          (K := K) (L := L) w₀).smul τ
          (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
            (K := K) (L := L) w₀
            (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
              (K := K) (L := L) w₀ x)) :=
      congrArg
        (fun z :
            ChosenFinitePlaceLocalPlaceBlock
              (K := K) (L := L) w₀ =>
          (chosenFinitePlaceLocalPlaceBlockAction
            (K := K) (L := L) w₀).smul τ z)
        (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_equiv_apply
          (K := K) (L := L) w₀ x).symm
    _ =
        chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
          (K := K) (L := L) w₀
          ((chosenFinitePlaceInducedIntegerUnitsAction
            (K := K) (L := L) w₀).smul τ
            (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
              (K := K) (L := L) w₀ x)) :=
      (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_smul
        (K := K) (L := L) w₀ τ
        (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
          (K := K) (L := L) w₀ x)).symm

end ChosenFinitePlace
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedFrobeniusEvaluation
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField

noncomputable local instance (priority := 50)
    padicCompletedFrobeniusEvaluationWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

noncomputable local instance
    padicCompletedFrobeniusEvaluationTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

noncomputable local instance
    padicCompletedFrobeniusEvaluationTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    padicCompletedFrobeniusEvaluationTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

noncomputable def padicCompletedUnramifiedFrobeniusIntegerEquiv
    (p : ℕ) [Fact p.Prime] :
    (padicCompletedUnramifiedCompleteDVF p).valuationSubring ≃+*
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring where
  toFun x :=
    ⟨padicCompletedUnramifiedFrobenius p
        (x : padicCompletedUnramifiedField p), by
      change
        padicCompletedUnramifiedValuation p
            (padicCompletedUnramifiedFrobenius p
              (x : padicCompletedUnramifiedField p)) ≤ 1
      rw [padicCompletedUnramifiedFrobenius_valuation]
      exact x.property⟩
  invFun x :=
    ⟨(padicCompletedUnramifiedFrobenius p).symm
        (x : padicCompletedUnramifiedField p), by
      change
        padicCompletedUnramifiedValuation p
            ((padicCompletedUnramifiedFrobenius p).symm
              (x : padicCompletedUnramifiedField p)) ≤ 1
      rw [← padicCompletedUnramifiedFrobenius_valuation p
          ((padicCompletedUnramifiedFrobenius p).symm
            (x : padicCompletedUnramifiedField p)),
        (padicCompletedUnramifiedFrobenius p).apply_symm_apply]
      exact x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (padicCompletedUnramifiedFrobenius p).symm_apply_apply x
  right_inv x := by
    apply Subtype.ext
    exact (padicCompletedUnramifiedFrobenius p).apply_symm_apply x
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (padicCompletedUnramifiedFrobenius p)
      (x : padicCompletedUnramifiedField p)
      (y : padicCompletedUnramifiedField p)
  map_add' x y := by
    apply Subtype.ext
    exact map_add (padicCompletedUnramifiedFrobenius p)
      (x : padicCompletedUnramifiedField p)
      (y : padicCompletedUnramifiedField p)

@[simp]
theorem padicCompletedUnramifiedFrobeniusIntegerEquiv_coe
    (p : ℕ) [Fact p.Prime]
    (x : (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
    ((padicCompletedUnramifiedFrobeniusIntegerEquiv p x :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
      padicCompletedUnramifiedField p) =
      padicCompletedUnramifiedFrobenius p
        (x : padicCompletedUnramifiedField p) :=
  rfl

@[simp]
theorem padicCompletedUnramifiedFrobeniusIntegerEquiv_symm_coe
    (p : ℕ) [Fact p.Prime]
    (x : (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
    (((padicCompletedUnramifiedFrobeniusIntegerEquiv p).symm x :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
      padicCompletedUnramifiedField p) =
      (padicCompletedUnramifiedFrobenius p).symm
        (x : padicCompletedUnramifiedField p) :=
  rfl

@[simp]
theorem padicCompletedUnitFrobeniusLiftEquiv_symm_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (b : padicCompletedUnramifiedField p) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        ((padicCompletedUnramifiedFrobenius p).symm b) := by
  apply (padicCompletedUnitFrobeniusLiftEquiv p n u).injective
  rw [(padicCompletedUnitFrobeniusLiftEquiv p n u).apply_symm_apply,
    padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
    (padicCompletedUnramifiedFrobenius p).apply_symm_apply]

theorem padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : padicCompletedLevelField p n)
    (hx :
      x ∈ (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring) :
    padicCompletedUnitFrobeniusLiftEquiv p n u x ∈
      (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let φ :
      base.valuationSubring ≃+* base.valuationSubring :=
    padicCompletedUnramifiedFrobeniusIntegerEquiv p
  let σ : L ≃+* L :=
    padicCompletedUnitFrobeniusLiftEquiv p n u
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  have hxIntegral : IsIntegral base.valuationSubring x :=
    (IsIntegralClosure.isIntegral_iff
      (A := target.valuationSubring)
      (R := base.valuationSubring)
      (B := L)).2 ⟨⟨x, hx⟩, rfl⟩
  have hcomp :
      (algebraMap base.valuationSubring L).comp φ.toRingHom =
        σ.toRingHom.comp (algebraMap base.valuationSubring L) := by
    apply RingHom.ext
    intro b
    change
      algebraMap E L ((φ b : base.valuationSubring) : E) =
        σ (algebraMap E L (b : E))
    rw [show φ = padicCompletedUnramifiedFrobeniusIntegerEquiv p by rfl,
      padicCompletedUnramifiedFrobeniusIntegerEquiv_coe,
      show σ = padicCompletedUnitFrobeniusLiftEquiv p n u by rfl,
      padicCompletedUnitFrobeniusLiftEquiv_algebraMap]
  have hσIntegral : IsIntegral base.valuationSubring (σ x) :=
    IsIntegral.map_of_comp_eq φ.toRingHom σ.toRingHom hcomp hxIntegral
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := base.valuationSubring)
        (B := L)).1 hσIntegral with
    ⟨z, hz⟩
  change target.valuation (σ x) ≤ 1
  rw [← hz]
  exact z.property

theorem padicCompletedUnitFrobeniusLiftEquiv_symm_mem_valuationSubring
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : padicCompletedLevelField p n)
    (hx :
      x ∈ (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm x ∈
      (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let φ :
      base.valuationSubring ≃+* base.valuationSubring :=
    (padicCompletedUnramifiedFrobeniusIntegerEquiv p).symm
  let σ : L ≃+* L :=
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  have hxIntegral : IsIntegral base.valuationSubring x :=
    (IsIntegralClosure.isIntegral_iff
      (A := target.valuationSubring)
      (R := base.valuationSubring)
      (B := L)).2 ⟨⟨x, hx⟩, rfl⟩
  have hcomp :
      (algebraMap base.valuationSubring L).comp φ.toRingHom =
        σ.toRingHom.comp (algebraMap base.valuationSubring L) := by
    apply RingHom.ext
    intro b
    change
      algebraMap E L ((φ b : base.valuationSubring) : E) =
        σ (algebraMap E L (b : E))
    rw [show φ =
        (padicCompletedUnramifiedFrobeniusIntegerEquiv p).symm by rfl,
      padicCompletedUnramifiedFrobeniusIntegerEquiv_symm_coe,
      show σ =
        (padicCompletedUnitFrobeniusLiftEquiv p n u).symm by rfl,
      padicCompletedUnitFrobeniusLiftEquiv_symm_algebraMap]
  have hσIntegral : IsIntegral base.valuationSubring (σ x) :=
    IsIntegral.map_of_comp_eq φ.toRingHom σ.toRingHom hcomp hxIntegral
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := base.valuationSubring)
        (B := L)).1 hσIntegral with
    ⟨z, hz⟩
  change target.valuation (σ x) ≤ 1
  rw [← hz]
  exact z.property

theorem padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring_iff
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : padicCompletedLevelField p n) :
    x ∈ (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring ↔
      padicCompletedUnitFrobeniusLiftEquiv p n u x ∈
        (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  constructor
  · exact padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring p n u x
  · intro hx
    have hback :=
      padicCompletedUnitFrobeniusLiftEquiv_symm_mem_valuationSubring
        p n u
        (padicCompletedUnitFrobeniusLiftEquiv p n u x) hx
    simpa using hback

noncomputable def padicCompletedUnitFrobeniusIntegerEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring ≃+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves
    (padicCompletedLevelCompleteDVF p n)
    (padicCompletedUnitFrobeniusLiftEquiv p n u)
    (padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring_iff
      p n u)

@[simp]
theorem padicCompletedUnitFrobeniusIntegerEquiv_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring) :
    ((padicCompletedUnitFrobeniusIntegerEquiv p n u x :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
      padicCompletedUnitFrobeniusLiftEquiv p n u
        (x : padicCompletedLevelField p n) :=
  rfl

@[simp]
theorem padicCompletedUnitFrobeniusIntegerEquiv_symm_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring) :
    (((padicCompletedUnitFrobeniusIntegerEquiv p n u).symm x :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
      (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
        (x : padicCompletedLevelField p n) := by
  apply (padicCompletedUnitFrobeniusLiftEquiv p n u).injective
  rw [(padicCompletedUnitFrobeniusLiftEquiv p n u).apply_symm_apply]
  simpa using
    (padicCompletedUnitFrobeniusIntegerEquiv_coe
      p n u
      ((padicCompletedUnitFrobeniusIntegerEquiv p n u).symm x)).symm

theorem padicCompletedUnitFrobeniusIntegerEquiv_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Continuous (padicCompletedUnitFrobeniusIntegerEquiv p n u) := by
  let target := padicCompletedLevelCompleteDVF p n
  let σ : padicCompletedLevelField p n ≃+*
      padicCompletedLevelField p n :=
    padicCompletedUnitFrobeniusLiftEquiv p n u
  let hpreserve :
      ∀ x : padicCompletedLevelField p n,
        x ∈ target.valuation.valuationSubring ↔
          σ x ∈ target.valuation.valuationSubring :=
    padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring_iff p n u
  let r : target.valuationSubring ≃+* target.valuationSubring :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u
  apply continuous_of_continuousAt_zero r
  rw [ContinuousAt, map_zero]
  have hadic : IsAdic target.maximalIdeal := rfl
  apply (hadic.hasBasis_nhds_zero.tendsto_right_iff).2
  intro m _
  apply (hadic.hasBasis_nhds_zero.mem_iff).2
  refine ⟨m, trivial, ?_⟩
  intro x hx
  exact
    (higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff
        target σ hpreserve m x).2 hx

theorem padicCompletedUnitFrobeniusIntegerEquiv_wittCoefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (a : padicCompletedUnramifiedWittRing p) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedLevelWittCoefficientHom p n a) =
      padicCompletedLevelWittCoefficientHom p n
        (WittVector.frobenius a) := by
  apply Subtype.ext
  change
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (((padicCompletedLevelWittCoefficientHom p n a :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n)) =
      (((padicCompletedLevelWittCoefficientHom p n
            (WittVector.frobenius a) :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n))
  rw [padicCompletedLevelWittCoefficientHom_apply,
    padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
    padicCompletedUnramifiedFrobenius_algebraMap_witt,
    padicCompletedLevelWittCoefficientHom_apply]

private theorem padicCompletedHasEval_map_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (r :
      (padicCompletedLevelCompleteDVF p n).valuationSubring →+*
        (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hr : Continuous r)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    PowerSeries.HasEval (r x) :=
  hx.map hr

theorem padicCompletedUnitFrobeniusIntegerEquiv_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    PowerSeries.HasEval
      (padicCompletedUnitFrobeniusIntegerEquiv p n u x) := by
  exact
    padicCompletedHasEval_map_continuous p n
      (padicCompletedUnitFrobeniusIntegerEquiv p n u).toRingHom
      (padicCompletedUnitFrobeniusIntegerEquiv_continuous p n u) x hx

theorem padicCompletedUnitFrobeniusIntegerEquiv_evaluation
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicCompletedUnramifiedWittRing p)) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedLevelPowerSeriesEval p n x hx f) =
      padicCompletedLevelPowerSeriesEval p n
        (padicCompletedUnitFrobeniusIntegerEquiv p n u x)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval p n u x hx)
        (PowerSeries.map WittVector.frobenius f) := by
  have hsource : HasSum
      (fun m : ℕ =>
        padicCompletedLevelWittCoefficientHom p n
            (PowerSeries.coeff m f) * x ^ m)
      (padicCompletedLevelPowerSeriesEval p n x hx f) := by
    rw [padicCompletedLevelPowerSeriesEval,
      PowerSeries.coe_eval₂Hom]
    exact PowerSeries.hasSum_eval₂
      (padicCompletedLevelWittCoefficientHom_continuous p n)
      hx f
  have hmapped := hsource.map
    (padicCompletedUnitFrobeniusIntegerEquiv p n u)
    (padicCompletedUnitFrobeniusIntegerEquiv_continuous p n u)
  have hmapped' : HasSum
      (fun m : ℕ =>
        padicCompletedLevelWittCoefficientHom p n
            (PowerSeries.coeff m
              (PowerSeries.map WittVector.frobenius f)) *
          (padicCompletedUnitFrobeniusIntegerEquiv p n u x) ^ m)
      (padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedLevelPowerSeriesEval p n x hx f)) := by
    convert hmapped using 1
    funext m
    simp only [Function.comp_apply, map_mul, map_pow,
      PowerSeries.coeff_map,
      padicCompletedUnitFrobeniusIntegerEquiv_wittCoefficientHom]
  apply HasSum.unique hmapped'
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (padicCompletedLevelWittCoefficientHom_continuous p n)
    (padicCompletedUnitFrobeniusIntegerEquiv_hasEval p n u x hx)
    (PowerSeries.map WittVector.frobenius f)

@[simp]
theorem padicCompletedUnitFrobeniusIntegerEquiv_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedPrimitiveRootInteger p n) =
      padicCompletedStandardPrimitivePointUnitAction p n u := by
  apply Subtype.ext
  change
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n))
  exact padicCompletedUnitFrobeniusLiftEquiv_primitiveRoot p n u

theorem
    padicCompletedUnitFrobeniusIntegerEquiv_multiplicativePrimitivePoint
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedMultiplicativePrimitivePoint p n) =
      padicCompletedMultiplicativePrimitivePointUnitAction p u n := by
  let lambda := padicCompletedPrimitiveRootInteger p n
  let hlambda := padicCompletedPrimitiveRootInteger_hasEval p n
  let H := padicCompletedStandardToMultiplicativeIntertwiner p
  let r :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u
  have hpoint :
      r lambda =
        padicCompletedStandardPrimitivePointUnitAction p n u := by
    simpa only [r, lambda] using
      padicCompletedUnitFrobeniusIntegerEquiv_primitiveRoot p n u
  calc
    r (padicCompletedMultiplicativePrimitivePoint p n) =
        padicCompletedLevelPowerSeriesEval p n
          (r lambda)
          (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
            p n u lambda hlambda)
          (PowerSeries.map WittVector.frobenius H) := by
      simpa only [r, lambda, hlambda, H,
        padicCompletedMultiplicativePrimitivePoint] using
        (padicCompletedUnitFrobeniusIntegerEquiv_evaluation
          p n u lambda hlambda H)
    _ =
        padicCompletedLevelPowerSeriesEval p n
          (padicCompletedStandardPrimitivePointUnitAction p n u)
          (padicCompletedStandardPrimitivePointUnitAction_hasEval p n u)
          H := by
      rw [padicCompletedStandardToMultiplicativeIntertwiner_frobenius]
      exact
        padicCompletedLevelPowerSeriesEval_congr_point p n
          (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
            p n u lambda hlambda)
          (padicCompletedStandardPrimitivePointUnitAction_hasEval p n u)
          hpoint H
    _ = padicCompletedMultiplicativePrimitivePointUnitAction p u n := by
      simpa only [lambda, hlambda, H,
        padicCompletedStandardPrimitivePointUnitAction,
        padicCompletedMultiplicativePrimitivePointUnitAction,
        padicCompletedMultiplicativeUnitEndomorphism,
        padicCompletedMultiplicativeScalarEndomorphismValue,
        padicCompletedMultiplicativePrimitivePoint] using
        (padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
          p n lambda hlambda
            (u : (padicLocalField p).valuationSubring))

end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlace
section
open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in
private noncomputable def chosenFinitePlaceDecompositionGroupEquivProvider
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  decompositionGroupEquivAlgebraicLocalizationAut
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

omit [NumberField L] in
private noncomputable abbrev
    chosenFinitePlaceLocalizedIntegerUnitsGaloisActionProvider
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction
      (Gal(
        ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
        ChosenFinitePlaceBaseCompletion (K := K) w₀))
      𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀]ˣ :=
  galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
    (ChosenFinitePlaceBaseCompletion (K := K) w₀)
    (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀)

omit [NumberField L] in
private noncomputable abbrev chosenFinitePlaceDecompositionGroupFintypeProvider
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Fintype
      (absoluteValueDecompositionGroup K
        (chosenFinitePlaceExtension (L := L) w₀).1) :=
  Fintype.ofFinite _

private theorem zpowers_generator_map
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∀ y : H, y ∈ Subgroup.zpowers (e g) := by
  intro y
  have hmem : e.symm y ∈ Subgroup.zpowers g :=
    hg (e.symm y)
  have himage : e (e.symm y) ∈
      (Subgroup.zpowers g).map e.toMonoidHom :=
    ⟨e.symm y, hmem, rfl⟩
  rw [MonoidHom.map_zpowers] at himage
  simpa using himage

private theorem subsingleton_of_equiv_of_equiv
    {A B C : Type*}
    (eAB : A ≃ B) (eBC : B ≃ C)
    (hC : Subsingleton C) :
    Subsingleton A :=
  ⟨fun _ _ ↦
    eAB.injective
      (eBC.injective (@Subsingleton.elim C hC _ _))⟩

private def underlyingEquivOfMulEquiv
    {A B : Type*} {mulA : Mul A} {mulB : Mul B}
    (e : @MulEquiv A B mulA mulB) : A ≃ B :=
  e.toEquiv

private theorem apply_of_zpowers_generator_map
    {G H : Type*} [Group G] [Group H]
    {P : H → Prop}
    (e : G ≃* H) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hP : ∀ h : H,
      (∀ y : H, y ∈ Subgroup.zpowers h) → P h) :
    P (e g) :=
  hP (e g) (zpowers_generator_map e g hg)

private theorem herbrandH0_subsingleton_of_action_and_group_equiv
    {G H A X : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    [CommGroup A] [MulDistribMulAction H A] [Mul X]
    (eGroup : G ≃* H)
    (eAction :
      X ≃*
        letI : MulDistribMulAction G A :=
          MulDistribMulAction.compHom A eGroup.toMonoidHom
        HerbrandH0 G A)
    (hH : Subsingleton (HerbrandH0 H A)) :
    Subsingleton X := by
  let : MulDistribMulAction G A :=
    MulDistribMulAction.compHom A eGroup.toMonoidHom
  let eChange :=
    herbrandH0CompMulEquiv (A := A) eGroup
  exact subsingleton_of_equiv_of_equiv
    eAction.toEquiv eChange.toEquiv hH

private theorem herbrandHMinusOne_subsingleton_of_action_and_group_equiv
    {G H A X : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    [CommGroup A] [MulDistribMulAction H A] [Mul X]
    (eGroup : G ≃* H) (g : G)
    (eAction :
      X ≃*
        letI : MulDistribMulAction G A :=
          MulDistribMulAction.compHom A eGroup.toMonoidHom
        HerbrandHMinusOne G A g)
    (hH : Subsingleton
      (HerbrandHMinusOne H A (eGroup g))) :
    Subsingleton X := by
  let : MulDistribMulAction G A :=
    MulDistribMulAction.compHom A eGroup.toMonoidHom
  let eChange :=
    herbrandHMinusOneCompMulEquiv
      (A := A) eGroup g
  exact subsingleton_of_equiv_of_equiv
    eAction.toEquiv eChange.toEquiv hH

omit [NumberField L] in
private theorem
    chosenFinitePlaceDecompositionGroupIntegerUnits_unramifiedHerbrand_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    let E := ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) w₀
    let H := absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) w₀).1
    letI : Fintype H :=
      chosenFinitePlaceDecompositionGroupFintypeProvider
        (K := K) (L := L) w₀
    letI : MulDistribMulAction H 𝒪[E]ˣ :=
      chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀
    Subsingleton (HerbrandH0 H 𝒪[E]ˣ) ∧
      Subsingleton
        (HerbrandHMinusOne H 𝒪[E]ˣ
          (subgroupGeneratorOfGenerator H σ hσ)) := by
  let vK := HeightOneSpectrum.adicAbv K w₀
  let w := chosenFinitePlaceExtension (L := L) w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let H := absoluteValueDecompositionGroup K w.1
  let eLocal :=
    chosenFinitePlaceDecompositionGroupEquivProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction
      (Gal(E / vK.Completion)) 𝒪[E]ˣ :=
    chosenFinitePlaceLocalizedIntegerUnitsGaloisActionProvider
      (K := K) (L := L) w₀
  let : Fintype H :=
    chosenFinitePlaceDecompositionGroupFintypeProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  let δ := subgroupGeneratorOfGenerator H σ hσ
  have hlocal :=
    apply_of_zpowers_generator_map eLocal δ
      (subgroupGeneratorOfGenerator_generates H σ hσ)
      (fun g hg ↦
        chosenFinitePlaceLocalizedIntegerUnits_unramifiedHerbrand_subsingleton
          (K := K) (L := L) w₀ g hg hunram)
  have hsmul :
      ∀ (h : H) (x : 𝒪[E]ˣ),
        (MulEquiv.refl 𝒪[E]ˣ)
            ((chosenFinitePlaceDecompositionGroupIntegerUnitsAction
              (K := K) (L := L) w₀).smul h x) =
          (MulDistribMulAction.compHom
            𝒪[E]ˣ eLocal.toMonoidHom).smul h
              ((MulEquiv.refl 𝒪[E]ˣ) x) := by
    intro h x
    exact
      chosenFinitePlaceDecompositionGroupIntegerUnitsAction_smul_eq_pullback
        (K := K) (L := L) w₀ h x
  let eActionH0 :=
    @herbrandH0EquivariantMulEquiv
      H 𝒪[E]ˣ 𝒪[E]ˣ _ _ _ _
      (chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀)
      (MulDistribMulAction.compHom 𝒪[E]ˣ eLocal.toMonoidHom)
      (MulEquiv.refl 𝒪[E]ˣ) hsmul
  let eActionHMinusOne :=
    @herbrandHMinusOneEquivariantMulEquiv
      H 𝒪[E]ˣ 𝒪[E]ˣ _ _ _ _
      (chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀)
      (MulDistribMulAction.compHom 𝒪[E]ˣ eLocal.toMonoidHom)
      (MulEquiv.refl 𝒪[E]ˣ) hsmul δ
  let eGroupH0 := herbrandH0CompMulEquiv (A := 𝒪[E]ˣ) eLocal
  let eGroupHMinusOne :=
    herbrandHMinusOneCompMulEquiv (A := 𝒪[E]ˣ) eLocal δ
  exact
    ⟨subsingleton_of_equiv_of_equiv
        (underlyingEquivOfMulEquiv eActionH0)
        (underlyingEquivOfMulEquiv eGroupH0) hlocal.1,
      subsingleton_of_equiv_of_equiv
        (underlyingEquivOfMulEquiv eActionHMinusOne)
        (underlyingEquivOfMulEquiv eGroupHMinusOne) hlocal.2⟩

omit [NumberField L] in

theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroup_unramifiedHerbrandH0_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    Subsingleton
      (HerbrandH0 (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w₀)) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let H := absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) w₀).1
  let : Fintype H :=
    chosenFinitePlaceDecompositionGroupFintypeProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  have hdecomp :=
    chosenFinitePlaceDecompositionGroupIntegerUnits_unramifiedHerbrand_subsingleton
      (K := K) (L := L) w₀ σ hσ hunram
  let eTensor := herbrandH0EquivariantMulEquiv
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
      (K := K) (L := L) w₀)
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
      (K := K) (L := L) w₀)
  let eShapiro :=
    inducedHerbrandH0EquivOfFiniteCyclic (B := 𝒪[E]ˣ) H σ hσ
  refine ⟨fun x y ↦ eTensor.injective ?_⟩
  refine eShapiro.injective ?_
  exact @Subsingleton.elim _ hdecomp.1 _ _

omit [NumberField L] in

theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroup_unramifiedHerbrandHMinusOne_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    Subsingleton
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w₀) σ) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let H := absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) w₀).1
  let : Fintype H :=
    chosenFinitePlaceDecompositionGroupFintypeProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  let δ := subgroupGeneratorOfGenerator H σ hσ
  have hdecomp :=
    chosenFinitePlaceDecompositionGroupIntegerUnits_unramifiedHerbrand_subsingleton
      (K := K) (L := L) w₀ σ hσ hunram
  let eTensor := herbrandHMinusOneEquivariantMulEquiv
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
      (K := K) (L := L) w₀)
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
      (K := K) (L := L) w₀)
    σ
  let eShapiro :=
    inducedHerbrandHMinusOneEquivOfFiniteCyclic (B := 𝒪[E]ˣ) H σ hσ
  refine ⟨fun x y ↦ eTensor.injective ?_⟩
  refine eShapiro.injective ?_
  exact @Subsingleton.elim _ hdecomp.2 _ _

end ChosenFinitePlace
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.DenseTorsion
section
open scoped Topology

noncomputable section

namespace KummerTheory

open LocalFieldTheory.Padic

theorem dense_torsion_pi_of_finite
    {ι : Type*} (G : ι → Type*)
    [(i : ι) → CommGroup (G i)]
    [(i : ι) → TopologicalSpace (G i)]
    [(i : ι) → Finite (G i)] :
    Dense
      (CommGroup.torsion ((i : ι) → G i) :
        Set ((i : ι) → G i)) := by
  classical
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  obtain ⟨S, u, hu, hSu⟩ :=
    isOpen_pi_iff.mp hU x hx
  let y : (i : ι) → G i :=
    fun i => if hi : i ∈ S then x i else 1
  refine ⟨y, hSu ?_, ?_⟩
  · intro i hi
    have hiS : i ∈ S := hi
    change (if _ : i ∈ S then x i else 1) ∈ u i
    simp only [hiS, ↓reduceDIte]
    exact (hu i hi).2
  · change IsOfFinOrder y
    let N := ∏ i ∈ S, orderOf (x i)
    have hN : 0 < N := by
      dsimp only [N]
      exact Finset.prod_pos fun i _ => orderOf_pos (x i)
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨N, hN, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · rw [Pi.pow_apply]
      dsimp only [y]
      rw [dite_eq_left hi]
      exact orderOf_dvd_iff_pow_eq_one.mp
        (Finset.dvd_prod_of_mem
          (fun j => orderOf (x j)) hi)
    · simp [y, hi]

theorem dense_torsion_cyclotomicFinitePart :
    Dense
      (CommGroup.torsion CyclotomicFinitePart :
        Set CyclotomicFinitePart) :=
  dense_torsion_pi_of_finite
    (fun p : Nat.Primes => padicUnitFiniteFactor p.1)

end KummerTheory
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedChangedUniformizerPrimitive
section
noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField

noncomputable def padicChangedCompletedPrimitivePolynomialInteger
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Polynomial
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring :=
  (standardLubinTatePrimitivePolynomial
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map
    (padicCompletedUnramifiedIntegerMap p)

noncomputable def padicChangedCompletedPrimitivePolynomial
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Polynomial (padicCompletedUnramifiedField p) :=
  (standardLubinTatePrimitivePolynomialOverField
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map
    (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))

theorem padicChangedCompletedPrimitivePolynomialInteger_map
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).map
        (algebraMap
          (padicCompletedUnramifiedCompleteDVF p).valuationSubring
          (padicCompletedUnramifiedField p)) =
      padicChangedCompletedPrimitivePolynomial p u n := by
  let O := (padicLocalField p).valuationSubring
  let A := (padicCompletedUnramifiedCompleteDVF p).valuationSubring
  let E := padicCompletedUnramifiedField p
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  let Q :=
    standardLubinTatePrimitivePolynomial
      (padicLocalField p) πu n
  have hmaps :
      (algebraMap A E).comp
          (padicCompletedUnramifiedIntegerMap p) =
        (algebraMap ℚ_[p] E).comp (algebraMap O ℚ_[p]) := by
    ext z
    exact padicCompletedUnramifiedIntegerMap_coe p z
  change
    (Q.map (padicCompletedUnramifiedIntegerMap p)).map
        (algebraMap A E) =
      (Q.map (algebraMap O ℚ_[p])).map
        (algebraMap ℚ_[p] E)
  rw [Polynomial.map_map, Polynomial.map_map, hmaps]

theorem padicChangedCompletedPrimitivePolynomialInteger_monic
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).Monic :=
  (standardLubinTatePrimitivePolynomial_monic
    (padicLocalField p)
    (standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map _

theorem padicChangedCompletedPrimitivePolynomial_monic
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomial p u n).Monic :=
  (standardLubinTatePrimitivePolynomialOverField_monic
    (padicLocalField p)
    (standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map _

theorem padicChangedCompletedPrimitivePolynomialInteger_natDegree
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).natDegree =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [padicChangedCompletedPrimitivePolynomialInteger,
    (standardLubinTatePrimitivePolynomial_monic
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).natDegree_map,
    standardLubinTatePrimitivePolynomial_natDegree, hcard]

theorem padicChangedCompletedPrimitivePolynomial_natDegree
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomial p u n).natDegree =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [padicChangedCompletedPrimitivePolynomial,
    (standardLubinTatePrimitivePolynomialOverField_monic
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).natDegree_map,
    standardLubinTatePrimitivePolynomialOverField_natDegree, hcard]

theorem padicChangedCompletedUniformizer_isUniformizer
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    let π :=
      padicIntEquivValuationSubring p (p : ℤ_[p])
    let πu :=
      standardLubinTateChangedUniformizer
        (padicLocalField p) π u
    (padicCompletedUnramifiedCompleteDVF p).valuation.IsUniformizer
      ((padicCompletedUnramifiedIntegerMap p πu :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
          padicCompletedUnramifiedField p) := by
  let target := padicCompletedUnramifiedCompleteDVF p
  let π := padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  let πE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  let uE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p
      (u : (padicLocalField p).valuationSubring)
  have hπ :
      target.valuation.IsUniformizer
        (πE : padicCompletedUnramifiedField p) := by
    simpa only [target, π, πE] using
      padicCompletedUnramifiedIntegerMap_isUniformizer p
  have huE : IsUnit uE :=
    u.isUnit.map (padicCompletedUnramifiedIntegerMap p)
  apply hπ.of_associated
  have hmul : padicCompletedUnramifiedIntegerMap p πu = uE * πE :=
    map_mul (padicCompletedUnramifiedIntegerMap p)
      (u : (padicLocalField p).valuationSubring) π
  exact hmul.symm ▸ (associated_unit_mul_right πE uE huE)

theorem
    padicChangedCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).IsWeaklyEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  rw [← padicCompletedUnramifiedIntegerMap_map_maximalIdeal p]
  exact
    (standardLubinTatePrimitivePolynomial_isEisensteinAt
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
      n).isWeaklyEisensteinAt.map
        (padicCompletedUnramifiedIntegerMap p)

theorem padicChangedCompletedPrimitivePolynomialInteger_isEisensteinAt
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).IsEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  let target := padicCompletedUnramifiedCompleteDVF p
  let π := padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  let πuE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p πu
  have hmonic :
      (padicChangedCompletedPrimitivePolynomialInteger p u n).Monic :=
    padicChangedCompletedPrimitivePolynomialInteger_monic p u n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).ne_top
    ?_ ?_
  · intro i hi
    exact
      (padicChangedCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
        p u n).mem hi
  · have hπu :
        target.valuation.IsUniformizer
          (πuE : padicCompletedUnramifiedField p) := by
      simpa only [target, π, πu, πuE] using
        padicChangedCompletedUniformizer_isUniformizer p u
    have hnotMem :
        πuE ∉ target.maximalIdeal ^ 2 :=
      target.uniformizer_not_mem_maximalIdeal_sq hπu
    simpa only [padicChangedCompletedPrimitivePolynomialInteger,
      Polynomial.coeff_map,
      standardLubinTatePrimitivePolynomial_coeff_zero,
      π, πu, πuE] using hnotMem

theorem padicChangedCompletedPrimitivePolynomialInteger_irreducible
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Irreducible
      (padicChangedCompletedPrimitivePolynomialInteger p u n) := by
  apply
    (padicChangedCompletedPrimitivePolynomialInteger_isEisensteinAt
      p u n).irreducible
      (IsLocalRing.maximalIdeal.isMaximal
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring).isPrime
      (padicChangedCompletedPrimitivePolynomialInteger_monic
        p u n).isPrimitive
  rw [padicChangedCompletedPrimitivePolynomialInteger_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    (Nat.pow_pos (Fact.out : p.Prime).pos)

theorem padicChangedCompletedPrimitivePolynomial_irreducible
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Irreducible (padicChangedCompletedPrimitivePolynomial p u n) := by
  have hmap :
      Irreducible
        ((padicChangedCompletedPrimitivePolynomialInteger p u n).map
          (algebraMap
            (padicCompletedUnramifiedCompleteDVF p).valuationSubring
            (padicCompletedUnramifiedField p))) := by
    have hmonic :=
      padicChangedCompletedPrimitivePolynomialInteger_monic p u n
    exact hmonic.irreducible_iff_irreducible_map_fraction_map.mp
        (padicChangedCompletedPrimitivePolynomialInteger_irreducible
          p u n)
  rwa [padicChangedCompletedPrimitivePolynomialInteger_map] at hmap

theorem padicChangedUniformizerThetaValue_isRoot_completedPrimitivePolynomial
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ((padicChangedCompletedPrimitivePolynomial p u n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  simpa only [padicChangedCompletedPrimitivePolynomial,
    Polynomial.map_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n)]
    using
    padicChangedUniformizerThetaValue_field_isRoot p u n

theorem padicChangedUniformizerThetaValue_isIntegral_completedBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegral (padicCompletedUnramifiedField p)
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  refine
    ⟨padicChangedCompletedPrimitivePolynomial p u n,
      padicChangedCompletedPrimitivePolynomial_monic p u n, ?_⟩
  rw [← Polynomial.eval_map]
  exact
    padicChangedUniformizerThetaValue_isRoot_completedPrimitivePolynomial
      p u n

theorem padicChangedUniformizerThetaValue_minpoly_completedBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    minpoly (padicCompletedUnramifiedField p)
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) =
      padicChangedCompletedPrimitivePolynomial p u n := by
  have hroot :
      Polynomial.aeval
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
              padicCompletedLevelField p n)
          (padicChangedCompletedPrimitivePolynomial p u n) =
        0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact
      padicChangedUniformizerThetaValue_isRoot_completedPrimitivePolynomial
        p u n
  have hmin :=
    minpoly.eq_of_irreducible
      (padicChangedCompletedPrimitivePolynomial_irreducible p u n)
      hroot
  rw [(padicChangedCompletedPrimitivePolynomial_monic
    p u n).leadingCoeff, inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

theorem padicChangedUniformizerThetaValue_adjoin_completedBase_eq_top
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField.adjoin
        (padicCompletedUnramifiedField p)
        ({((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  apply
    (Field.primitive_element_iff_minpoly_natDegree_eq
      (padicCompletedUnramifiedField p)
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n)).2
  rw [padicChangedUniformizerThetaValue_minpoly_completedBase,
    padicChangedCompletedPrimitivePolynomial_natDegree]
  let pb := padicCompletedPrimitivePowerBasis p n
  calc
    (p - 1) * p ^ n =
        (padicCompletedPrimitivePolynomial p n).natDegree :=
      (padicCompletedPrimitivePolynomial_natDegree p n).symm
    _ =
        (minpoly (padicCompletedUnramifiedField p) pb.gen).natDegree := by
      rw [show pb.gen = padicCompletedPrimitiveRoot p n by
        exact padicCompletedPrimitivePowerBasis_gen p n]
      rw [padicCompletedPrimitiveRoot_minpoly]
    _ = pb.dim := pb.natDegree_minpoly
    _ =
        Module.finrank (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) :=
      pb.finrank.symm

noncomputable def padicChangedUniformizerThetaPowerBasis
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    PowerBasis (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) := by
  apply PowerBasis.ofAdjoinEqTop
    (padicChangedUniformizerThetaValue_isIntegral_completedBase p u n)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (padicChangedUniformizerThetaValue_isIntegral_completedBase
        p u n).isAlgebraic,
    padicChangedUniformizerThetaValue_adjoin_completedBase_eq_top,
    IntermediateField.top_toSubalgebra]

@[simp]
theorem padicChangedUniformizerThetaPowerBasis_gen
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedUniformizerThetaPowerBasis p u n).gen =
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end LubinTate

end
end


-- GaloisCohomology.Kummer.Concrete.MaximalKummerSubgroup
section
noncomputable section

namespace KummerTheory

variable (K : Type) [Field K]

def maximalKummerSubgroup (n : ℕ+) : KummerSubgroup K n :=
  ⟨⊤, le_top⟩

theorem restrictedNthPowersSubgroup_maximal_eq (n : ℕ+) :
    restrictedNthPowersSubgroup n (maximalKummerSubgroup K n) =
      (powMonoidHom (n : ℕ) : (⊤ : Subgroup Kˣ) →* (⊤ : Subgroup Kˣ)).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb⟩ :=
      (mem_restrictedNthPowersSubgroup_iff n
        (maximalKummerSubgroup K n)).1 ha
    exact (MonoidHom.mem_range (G := (⊤ : Subgroup Kˣ))).2
      ⟨⟨b, Subgroup.mem_top b⟩, Subtype.ext hb⟩
  · intro ha
    obtain ⟨b, hb⟩ :=
      (MonoidHom.mem_range (G := (⊤ : Subgroup Kˣ))).1 ha
    exact
      (mem_restrictedNthPowersSubgroup_iff n
        (maximalKummerSubgroup K n)).2
        ⟨b.1, congrArg Subtype.val hb⟩

noncomputable def maximalRestrictedRadicalQuotientEquiv (n : ℕ+) :
    Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range ≃*
      RestrictedRadicalQuotient n (maximalKummerSubgroup K n) :=
  ((LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
        Kˣ (⊤ : Subgroup Kˣ) (n : ℕ) Subgroup.topEquiv.symm).trans
      (QuotientGroup.congr
        ((powMonoidHom (n : ℕ) : (⊤ : Subgroup Kˣ) →* (⊤ : Subgroup Kˣ)).range)
        (restrictedNthPowersSubgroup n (maximalKummerSubgroup K n))
        (MulEquiv.refl (⊤ : Subgroup Kˣ))
        ((Subgroup.map_id _).trans
          (restrictedNthPowersSubgroup_maximal_eq K n).symm))).trans
    (restrictedRadicalQuotientMulEquiv
      n (maximalKummerSubgroup K n)).symm

end KummerTheory

end
end

