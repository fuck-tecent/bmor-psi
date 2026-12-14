import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Basic

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PublishedInputs.lean
Apache License 2.0.
-/

namespace OAI



namespace JointDickman.PublishedInputs

open Filter MeasureTheory
open scoped Topology


noncomputable def realShortAverage (f : ArithmeticFunction ℝ) (H z : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / H


noncomputable def complexShortAverage (f : ArithmeticFunction ℂ) (H z : ℝ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / (H : ℂ)


noncomputable def realLongAverage (f : ArithmeticFunction ℝ) (X : ℝ) : ℝ :=
  realShortAverage f X X



def RealShortIntervalInput : Prop :=
  ∃ r : ℝ → ℝ,
    Tendsto r atTop (𝓝 0) ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative →
      (∀ n : ℕ, |f n| ≤ 1) →
      ∀ H X : ℝ, 2 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X,
          |realShortAverage f H z - realLongAverage f X| ^ 2) ≤ r H


noncomputable def primeDistanceSquared (f : ArithmeticFunction ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) /
      (p : ℝ)


noncomputable def minimumDistance (f : ArithmeticFunction ℂ) (X : ℝ) : ℝ :=
  sInf ((fun t : ℝ => primeDistanceSquared f X t) '' Set.Icc (-X) X)



def ComplexShortIntervalInput : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ H X : ℝ, 10 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X, ‖complexShortAverage f H z‖ ^ 2) ≤
          C * ((1 + minimumDistance f X) * Real.exp (-minimumDistance f X) +
            (Real.log (Real.log H) / Real.log H) ^ 2 +
            (Real.log X) ^ (-(1 : ℝ) / 50))

end JointDickman.PublishedInputs

end OAI
