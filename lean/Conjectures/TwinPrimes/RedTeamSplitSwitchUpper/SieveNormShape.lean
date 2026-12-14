import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape

open Finset Filter ChenCore Dyadic2k.RI

namespace TwinSwitch.Sieve

noncomputable def actualCut (i : Fin 160) (X : ℕ) : ℝ :=
  if i.val < 80 then (X : ℝ)^stop i else (X : ℝ) + 1

noncomputable def smallThreshold (X : ℕ) (u : ℝ) : ℕ := ⌈(X : ℝ)^u⌉₊ - 1

noncomputable def seedLevel (X M : ℕ) (u : ℝ) : ℕ := ⌊(X : ℝ)^((M : ℝ)*u)⌋₊

noncomputable def fullWeight (i : Fin 160) (X : ℕ) (u : ℝ) (seed : ArithmeticFunction ℝ) :=
  seed * prunedArithmetic (sieveLarge i X u) (sieveLevel i X) (actualCut i X)

/-- The chosen small-prime upper weight has the physical support and density needed for the band. -/
def MassReady (i : Fin 160) (η u : ℝ) (M X : ℕ) (seed : ArithmeticFunction ℝ) : Prop :=
  let P := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let U := seedLevel X M u
  (∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) ∧
  (∀ n, |seed n| ≤ 1) ∧
  HasPrimeSupport P seed ∧
  (∀ m, m ≠ 0 → sieveSetIndicator P m ≤ divisorSum seed m) ∧
  oddTotientMass (U * sieveLevel i X) (fullWeight i X u seed) ≤
    (rate i + η) * twinConst / Real.log X

def Normalization : Prop :=
  ∀ i : Fin 160, ∀ η : ℝ, 0 < η → ∀ u₁ : ℝ, 0 < u₁ →
    ∃ (M : ℕ) (u : ℝ), 0 < M ∧ 0 < u ∧ u < u₁ ∧ (M : ℝ)*u < binSlack / 100 ∧
      ∀ᶠ X : ℕ in atTop, ∃ seed : ArithmeticFunction ℝ, MassReady i η u M X seed

end TwinSwitch.Sieve
