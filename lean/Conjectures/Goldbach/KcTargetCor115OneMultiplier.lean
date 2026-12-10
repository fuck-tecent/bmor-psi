import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Final
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Upper
import Conjectures.Goldbach.KcTargetCor115OneMultiplier.Cor115

theorem Conjectures.Goldbach.KcTargetCor115OneMultiplier : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (γ β μ σ : ℝ), 0 < γ → 0 ≤ β → 0 ≤ μ → 0 < σ → β + μ + σ < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ Ts : Finset ℕ, (∀ N ∈ Ts, Even N ∧ (X : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) → (Ts.card : ℝ) ≤ (Real.log X) ^ β →
      ∀ b m : ℕ, 1 ≤ m → (m : ℝ) ≤ (Real.log X) ^ μ → Nat.Coprime b m →
        ∃ (a : ℕ) (r : Fin k → ℕ), a = ∏ i : Fin k, r i ∧ (∀ i : Fin k, Nat.Prime (r i)) ∧ Function.Injective r ∧
          (∀ N ∈ Ts, ∀ i : Fin k, ¬ (r i ∣ N)) ∧
          (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (k : ℝ) - 1) / 6) ∧ a % m = b % m ∧
          (      let S := fun N : ℕ => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      let R := fun (N a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
      let Sa := fun (N a : ℕ) => S N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
          ∀ N ∈ Ts, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → 1 ≤ y - x →
            |R N a x y - Sa N a * (y - x) / (a : ℝ)| ≤
              (Real.log X) ^ (-σ) * Sa N a / (a : ℝ) * ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x))) := by
  exact KcCor115.cor115_of_strong KcThm114.supStrong KcSec10.SievePair.sieveUpper
