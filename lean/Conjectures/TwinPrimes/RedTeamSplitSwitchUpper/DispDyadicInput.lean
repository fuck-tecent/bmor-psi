import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveRemainder
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmall

open Finset Filter

namespace TwinSwitch.Disp

def blockCutoffPower (A B : ℕ) : ℕ :=
  (2*A + (2^(2*B)+1)) + 2*(2^(B+1)+1)+8

noncomputable def blockCutoff (X A B : ℕ) : ℕ :=
  ⌊(Real.log (X : ℝ))^(blockCutoffPower A B)⌋₊

/-- Uniform high-conductor estimate for one box in the three modulus columns. -/
def DyadicHighDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U V Q R S : ℕ) (I : Finset ℕ),
      9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape (Sieve.binSlack/2) t q r s →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
      (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
      1 ≤ Q → (Q : ℝ) ≤ 2*(X : ℝ)^q →
      1 ≤ R → (R : ℝ) ≤ 2*(X : ℝ)^r →
      1 ≤ S → (S : ℝ) ≤ 2*(X : ℝ)^s →
      ∀ (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ),
        (∀ n, ‖α n‖ ≤ (n.divisors.card : ℝ)^B) →
        (∀ n, ¬ Odd n → α n = 0) →
        (∀ v w, ‖β v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
        (∀ v w, ¬ Odd (v*w) → β v w = 0) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u₀ ≤ (p : ℝ)) →
        ‖∑ u ∈ Icc Q (2*Q), ∑ v ∈ Icc R (2*R), ∑ w ∈ Icc S (2*S),
            α u * β v w * highRect I (Sieve.ordinary U V) (u*v*w) (blockCutoff X A B)‖ ≤
          C * X / (Real.log X)^A

end TwinSwitch.Disp
