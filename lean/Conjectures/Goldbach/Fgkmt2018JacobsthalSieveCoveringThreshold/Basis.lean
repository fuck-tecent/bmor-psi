import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/- Adapted for Goldbach Proofs from the Open Math Agents proof of Erdos 687, FGKMT variant. Apache-2.0. See provenance in the entry module. -/

def Green46.IsCoveredByResidues (X Y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 Y, ∃ p ≤ X, Nat.Prime p ∧ m ≡ a p [MOD p]

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R1

open Filter Finset

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x : ℕ in atTop, ∃ a b : ℕ → ℕ,
    let y := c * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)
    let z := (x : ℝ) ^ (Real.log (Real.log (Real.log x)) / (4 * Real.log (Real.log x)))
    (((Finset.Ioc x ⌊y⌋₊).filter fun q => q.Prime ∧
        (∀ s ≤ ⌊z⌋₊, s.Prime → Real.log x ^ 20 < s → ¬ (q ≡ a s [MOD s])) ∧
        (∀ p ≤ x, p.Prime → (x : ℝ) / 2 < p → ¬ (q ≡ b p [MOD p]))).card : ℝ) ≤
      C₁ * x / Real.log x

def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    (((Finset.Icc 1 ⌊(x : ℝ) * Real.log x⌋₊).filter fun n : ℕ => ∀ p : ℕ, p ≤ n → p.Prime → p ∣ n →
        (p : ℝ) ≤ (x : ℝ) ^ (Real.log (Real.log (Real.log x)) / (4 * Real.log (Real.log x)))).card
      : ℝ) ≤ x / Real.log x

def H3 : Prop :=
  ∀ A : ℝ, ∃ C : ℕ, ∀ᶠ x : ℕ in atTop,
    A * x / Real.log x ≤ (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ)

end OMA.R_Erdos687_erdos_687_variants_fgkmt_R1
