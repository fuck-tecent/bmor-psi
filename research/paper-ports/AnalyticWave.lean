import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Order.Interval.Finset.Nat

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def ScaledSieveProfileIntegral : Prop :=
  by
    classical
    exact
      ∀ (F G : ℝ → ℝ) (R a b : ℝ),
        R ≠ 0 →
        (∀ u ∈ Set.uIcc a b, u ≠ 0) →
        (∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun s => s * F s) (G (R / u - 1)) (R / u)) →
        IntervalIntegrable (fun u => G (R / u - 1) / u ^ 2) MeasureTheory.volume a b →
        F (R / a) / a - F (R / b) / b = ∫ u in a..b, G (R / u - 1) / u ^ 2

def SieveProfileInverseSquareTail : Prop :=
  by
    classical
    exact
      ∀ (D : ℝ → ℝ) (s₀ s : ℝ),
        3 ≤ s₀ →
        s₀ ≤ s →
        AntitoneOn D (Set.Ici 2) →
        (∀ u ≥ s₀, HasDerivAt (fun v => v * D v) (-D (u - 1)) u) →
        D s ≤ (s₀ ^ 2 * D s₀) / s ^ 2

def CorradiSquarefreeGcdTail : Prop :=
  by
    classical
    exact
      ∀ (H G₀ : ℕ), 4 ≤ H → 1 ≤ G₀ →
        (∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), ((H / g : ℕ) : ℝ)) ≤
          ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * Real.exp (5 * Real.sqrt (Real.log (H : ℝ)))

def CorradiRankinSmoothTail : Prop :=
  by
    classical
    exact
      ∀ (z S₀ X : ℕ), 8 ≤ z → 1 ≤ S₀ →
        (∑ s ∈ (Finset.Icc 1 X).filter
          (fun s => S₀ ≤ s ∧ 1 ≤ s ∧ ∀ p ∈ s.primeFactors, p ≤ z),
            (1 : ℝ) / (s : ℝ)) ≤
          (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ))

def DirichletLfunctionHalfPlaneNorm : Prop :=
  by
    classical
    exact
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ s : ℂ, 0 < s.re →
          ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re

def NonprincipalWeightedApDiscrepancy : Prop :=
  by
    classical
    exact
      ∀ (s : Finset ℕ) (α : ℕ → ℝ) (j h : ℕ) [NeZero j],
        h.Coprime j → ∀ (k : ℕ) (M : ℝ), 0 ≤ M →
        (∀ χ : DirichletCharacter ℂ j, χ ≠ 1 →
          ‖∑ n ∈ s, ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ (n : ZMod j)‖ ≤ M) →
          |(∑ n ∈ s.filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n) -
            (∑ n ∈ s.filter (fun n => n.Coprime (k*j)), α n) / (Nat.totient j : ℝ)| ≤ M

end
end GoldbachPaperPorts
