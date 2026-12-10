import Mathlib
import Main
import Conjectures.Goldbach.KcTargetThm18ExceptionalSet.ExceptionalSet

theorem Conjectures.Goldbach.KcTargetThm18ExceptionalSet : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
    a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
  ∃ E : Finset ℕ, E ⊆ (Finset.Icc 1 N).filter inA ∧
    (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C₁ * L ^ (-γ / 2) ∧
    (E.card : ℝ) ≤ C₂ * (Real.log L) ^ k * L ^ (-γ / 2) * (((Finset.Icc 1 N).filter inA).card : ℝ) ∧
    ∀ a ∈ (Finset.Icc 1 N).filter inA, a ∉ E → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
      |R a x y - Sa a * (y - x) / (a : ℝ)| ≤ L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ)) := by
  exact KcThm18.thm18_exceptional_set_of_grh (fun Q _ χ s hs0 hs1 hz => LFunction_eq_zero_re Q χ s hs0 hs1 hz)
