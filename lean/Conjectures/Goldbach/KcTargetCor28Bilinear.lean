import Mathlib
import Conjectures.Goldbach.KcTargetCor28Bilinear.Reduction
import Conjectures.Goldbach.KcTargetThm26BilinearV2

theorem Conjectures.Goldbach.KcTargetCor28Bilinear : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C A : ℝ), 0 < C → 0 < A →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∃ B₀ : ℝ, 2 ≤ B₀ ∧
      ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  let L := Real.log (N : ℝ);
  let z := Real.exp (L ^ ζ);
  ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
  let G := fun (c : ℕ → ℂ) (u : ℕ) => (1 / (V : ℂ)) *
    ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ u), c (u / a);
    ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
      ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
        ∀ u v : ℕ, η * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η) * (N : ℝ) →
          ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
            (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0) →
            ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
              ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                  (if Nat.Coprime m N then (1 : ℂ) else 0) *
                  ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
                    β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-A)) := by
  exact KcCor28.cor28_of_thm26 Conjectures.Goldbach.KcTargetThm26BilinearV2
