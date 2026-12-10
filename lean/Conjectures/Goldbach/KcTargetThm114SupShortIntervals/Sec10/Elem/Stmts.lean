import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! The three frozen statements of the Section 10 cluster (copied verbatim from the task
templates via KT's skeleton), as named propositions.  Block (d), KTd. -/

namespace KcThm114

open Finset Complex

/-- Frozen statement of L-goldbach-kc-target-thm114-part-i, verbatim. -/
def PartIStmt : Prop :=
  ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (γ : ℝ), 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∀ c₁ : ℝ, 0 < c₁ → ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ D : ℝ, 0 ≤ D → D < 2 * γ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → c₁ * (N : ℝ) / L ^ D ≤ y - x →
      |(∑ a ∈ (Finset.Icc 1 N).filter inA, R a x y) - (Real.log 2) ^ k * S * (y - x)| ≤
        C₀ * L ^ (-(γ - D / 2)) * (Real.log 2) ^ k * S * (y - x))

/-- Frozen statement of L-goldbach-kc-target-thm114-sup-short-intervals, verbatim. -/
def SupStmt : Prop :=
  ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (γ : ℝ), 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
  ∀ (Pm Pp l : ℝ), 0 ≤ Pm → Pm < Pp → Pp ≤ (N : ℝ) → 1 ≤ l → l ≤ Pp - Pm →
    ∀ J : ℕ → ℝ × ℝ, (∀ a ∈ (Finset.Icc 1 N).filter inA, Pm ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ Pp ∧
        (J a).2 - (J a).1 ≤ l) →
      ∑ a ∈ (Finset.Icc 1 N).filter inA, |R a (J a).1 (J a).2 - Sa a * ((J a).2 - (J a).1) / (a : ℝ)| ≤
        C₀ * L ^ (-γ) * Real.sqrt l * (Pp * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4))

/-- Frozen statement of L-goldbach-kc-target-cor115-one-multiplier, verbatim. -/
def Cor115Stmt : Prop :=
  ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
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
              (Real.log X) ^ (-σ) * Sa N a / (a : ℝ) * ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x)))

end KcThm114
