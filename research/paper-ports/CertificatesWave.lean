import Mathlib
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def LinnikEmpiricalExceptionCountZero : Prop :=
  by
    classical
    exact
      let goldbach : ℕ → Prop := fun N =>
          Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
      let empirical : Prop :=
        ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → goldbach N
      let exceptional : ℝ → ℕ := fun X =>
        ((Finset.range (Nat.floor X + 1)).filter
          (fun N => 4 ≤ N ∧ Even N ∧ ¬ goldbach N)).card
      show Prop from empirical →
        ∀ X : ℝ, X ≤ ((4 * 10 ^ 18 : ℕ) : ℝ) → exceptional X = 0

def LinnikFiniteShortIntervalBase : Prop :=
  by
    classical
    exact
      let goldbach : ℕ → Prop := fun N =>
          Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
      let empirical : Prop :=
        ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → goldbach N
      show Prop from empirical →
        ∀ (C X : ℝ), 2 ≤ C → 4 ≤ X → X < ((4 * 10 ^ 18 : ℕ) : ℝ) →
        ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + C * (Real.log X) ^ 2 ∧ goldbach N

def LinnikFouradicExceptionClosure : Prop :=
  by
    classical
    exact
      let goldbach : ℕ → Prop := fun N =>
          Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
      let empirical : Prop :=
        ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → goldbach N
      let exceptional : ℝ → ℕ := fun X =>
        ((Finset.range (Nat.floor X + 1)).filter
          (fun N => 4 ≤ N ∧ Even N ∧ ¬ goldbach N)).card
      show Prop from empirical →
        ∀ C : ℝ, 0 ≤ C →
        (∀ Y : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ Y →
          (exceptional Y : ℝ) - (exceptional (Y / 4) : ℝ) ≤
            C * Real.sqrt Y * (Real.log Y) ^ 3) →
        ∀ X : ℝ, 4 ≤ X →
          (exceptional X : ℝ) ≤ (2 * C) * Real.sqrt X * (Real.log X) ^ 3

def CharTwoPolynomialFrobeniusSplit : Prop :=
  by
    classical
    exact
      ∀ F : Polynomial (ZMod 2),
        let even : Polynomial (ZMod 2) :=
          ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))
        let odd : Polynomial (ZMod 2) :=
          ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))
        F = even ^ 2 + Polynomial.X * odd ^ 2

def CharTwoFrobeniusSquarefreeCoprime : Prop :=
  by
    classical
    exact
      ∀ (K : Type*) [Field K] [CharP K 2] [Finite K] (F₀ F₁ : Polynomial K),
        Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) ↔ IsCoprime F₀ F₁

def BinaryPolynomialPrimeProductDivisibility : Prop :=
  by
    classical
    exact
      ∀ (s : Finset (Polynomial (ZMod 2))) (M : Polynomial (ZMod 2)),
        (∀ P ∈ s, Prime P) →
        ((∏ P ∈ s, P) ∣ M ↔ ∀ P ∈ s, P ∣ M)

def DirectedRationalExpBounds : Prop :=
  by
    classical
    exact
      ∀ {argument : ℚ} {scale terms : ℕ},
        0 ≤ argument → argument ≤ (scale : ℚ) → 0 < scale → 0 < terms →
        let reduced := argument / scale
        let series := ∑ k ∈ Finset.range terms, reduced ^ k / k.factorial
        let interval : ℚ × ℚ :=
          (series ^ scale, (series + reduced ^ terms * (terms + 1) / ((terms.factorial : ℚ) * terms)) ^ scale)
        (interval.1 : ℝ) ≤ Real.exp (argument : ℝ) ∧ Real.exp (argument : ℝ) ≤ (interval.2 : ℝ)

def DirectedRationalLogStep : Prop :=
  by
    classical
    exact
      ∀ {numerator denominator : ℕ}, 0 < denominator → denominator ≤ numerator → ∀ terms : ℕ,
        let interval : ℚ × ℚ :=
          if numerator = denominator then (0, 0) else
            let y : ℚ := ((numerator : ℚ) - denominator) / (numerator + denominator)
            let series := ∑ k ∈ Finset.range terms, (2 : ℚ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
            (series, series + 2 / (2 * terms + 1) * y ^ (2 * terms + 1) / (1 - y ^ 2))
        (interval.1 : ℝ) ≤ Real.log ((numerator : ℝ) / denominator) ∧
          Real.log ((numerator : ℝ) / denominator) ≤ (interval.2 : ℝ)

def SwitchedMovingRadiusNumericBounds : Prop :=
  by
    classical
    exact
      ∀ {length : ℝ}, 46.43 ≤ length → length ≤ 46.67 →
        let radius :=
          Real.exp (-4 + 19 * length / 80) *
            ((1 + Real.exp ((length - 75) / 3)) / (49 / 30 + Real.exp ((length - 75) / 3)))
        689 < radius ∧ radius < 731 ∧
          77 < Real.exp (3 * length / 32) ∧ Real.exp (3 * length / 32) < 80

end
end GoldbachPaperPorts
