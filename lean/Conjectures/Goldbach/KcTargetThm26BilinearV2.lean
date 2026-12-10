import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Assembly
import Conjectures.Goldbach.KcTargetThm26BilinearV2.VLower
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor

theorem Conjectures.Goldbach.KcTargetThm26BilinearV2 : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C A : ℝ), 0 < C → 0 < A →
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ B₀ : ℝ, 2 ≤ B₀ ∧
        ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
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
      η * (N : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
      ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ → ∀ c₂ d₂ : ℕ, M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
        (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, m * n ≤ (1 - η) * N) →
        ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
          (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) →
          (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N) → β n = 0) →
          (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t : ℝ, |t| ≤ L ^ A₁ →
            ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
              ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) →
          (∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P₀ : ℝ, Real.exp (lam 1) / 2 ≤ P₀ → P₀ ≤ Real.exp (2 * lam 1) →
              ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
                ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime, χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
                  P₀ * L ^ (-A₁)) →
          ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
            ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, α m * β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-A)) := by
  exact KcThm26.thm26_of_blocks KcThm26.prop33 KcThm26.prop34 KcThm26.vLower
