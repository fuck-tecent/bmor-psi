import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval

theorem Conjectures.Goldbach.KcTargetThm17ErrorTerm : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ γ : ℝ, 0 < γ → ∀ k : ℕ, 6 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  |(∑ a ∈ (Finset.Icc 1 N).filter inA, ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) - (Real.log 2) ^ k * S * (N : ℝ)| ≤
    C₀ * L ^ (-γ) * (Real.log 2) ^ k * S * (N : ℝ)) := by
  intro hz γ hγ k hk
  obtain ⟨B, hB, hi⟩ :=
    Conjectures.Goldbach.KcTargetThm16Interval hz 0 γ le_rfl hγ k (by simpa only [zero_add] using hk)
  obtain ⟨C, hC, N₀, hN₀⟩ := hi 1 zero_lt_one
  refine ⟨B, hB, C, hC, N₀, ?_⟩
  intro N hN hEven
  simpa only [sub_zero] using
    hN₀ N hN hEven 0 N le_rfl (Nat.cast_nonneg N) le_rfl (by simp)
