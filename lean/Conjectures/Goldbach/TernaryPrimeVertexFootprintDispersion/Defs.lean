import Mathlib

open scoped BigOperators

noncomputable section

namespace TernaryFootprint

def W (X S : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun a => X < S - a ∧ S - a ≤ 2 * X)

def R (X S : ℕ) : ℝ :=
  ∑ a ∈ (W X S).filter (fun a => a.Prime ∧ (S - a).Prime),
    Real.log (a : ℝ) * Real.log ((S - a : ℕ) : ℝ)

def K (X S : ℕ) : ℝ :=
  2 * ((W X S).card : ℝ) *
    ∏ l ∈ (Finset.Icc 3 (4 * X)).filter Nat.Prime,
      (1 - 1 / ((l : ℝ) - 1) ^ 2) *
        (if l ∣ S then 1 + 1 / ((l : ℝ) - 2) else 1)

def P (H : ℕ) : Finset ℕ :=
  (Finset.Ioc H (2 * H)).filter (fun p => Odd p ∧ p.Prime)

def E (X H M : ℕ) : ℝ :=
  ∑ p ∈ P H, Real.log (p : ℝ) * (R X (M - p) - K X (M - p)) ^ 2

def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def series (n : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

def theta (H : ℕ) : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 32)

def InRange (X H M : ℕ) : Prop :=
  H ^ 30 ≤ X ∧ X < (H + 1) ^ 30 ∧
    5 * X + 4 * H ≤ 2 * M ∧ 2 * M ≤ 7 * X ∧ Odd M

def BoxControl : Prop :=
  ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ 16 ≤ X₀ ∧
    ∀ X H M : ℕ, X₀ ≤ X → InRange X H M →
      ∃ bad : Finset ℕ,
        (bad.card : ℝ) ≤ C * (H : ℝ) ^ ((3 : ℝ) / 4) * Real.log (3 * (X : ℝ)) ^ 9 ∧
        ∀ p ∈ P H, p ∉ bad →
          |R X (M - p) - ((W X (M - p)).card : ℝ) * series (M - p)| ≤
            C * (X : ℝ) * series (M - p) * theta H

def Result : Prop :=
  ∃ d X₀ : ℕ, 2 ≤ d ∧ 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ X H M : ℕ, X₀ ≤ X → H ^ 30 ≤ X → X < (H + 1) ^ 30 →
      5 * X + 4 * H ≤ 2 * M → 2 * M ≤ 7 * X → Odd M →
        E X H M ^ d ≤ C * (H : ℝ) ^ d * (X : ℝ) ^ (2 * d - 1)

end TernaryFootprint
