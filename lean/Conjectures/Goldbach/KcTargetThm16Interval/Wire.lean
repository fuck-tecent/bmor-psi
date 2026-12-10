import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.IntervalDeduction
import Conjectures.Goldbach.KcTargetThm16Interval.BilinearSharp
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Reduction
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr

namespace KcThm16

private theorem prop103ii : Prop103iiStmt := by
  classical
  intro hGRH hQ7f θ₂ ζ ϱ ι δ C E γ₀ hθ₂ hθ₂' hθ₂ζ hζ hι hϱ hϱ' hδ hδ' hC hE hF hγ k hk hk₁ hk₂
  obtain ⟨B, K, hB, hK, N₀, _, h⟩ :=
    prop103_ii_of_34 (prop34_sharp_of_contr minContrSharpForAllA0) hGRH hQ7f
      θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ hι hϱ hϱ' hδ hδ' hC hE hF hγ hk hk₁ hk₂
  refine ⟨B, K, hB, hK, N₀, ?_⟩
  intro N hN _ L z lam hfam M₁ M₂ hrange β hsupp hβ u₁ u₂ hu₁ _ hu₂ c hc
  rcases hrange with ⟨hM₁, hM₂, hlo, hhi, _⟩
  have hs := h N hN lam hfam M₁ M₂ hM₁ hM₂ hlo hhi (M₁ + 1) (2 * M₁) le_rfl le_rfl β hβ
    (fun n hout => by
      by_contra hn
      obtain ⟨hl, hr⟩ := hsupp n hn
      exact hout ⟨Nat.succ_le_of_lt hl, hr⟩) u₁ u₂ hu₁ hu₂ c hc
  have hI (a b : ℕ) : Finset.Icc (a + 1) b = Finset.Ioc a b :=
    Finset.Icc_succ_left_eq_Ioc a b
  simpa only [hI, Finset.mem_Ioc, and_assoc] using hs

theorem thm16_interval_of_grh (hGRH : GRHHyp) :
(∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∀ c₁ : ℝ, 0 < c₁ → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → c₁ * (N : ℝ) / L ^ D ≤ y - x →
    |(∑ a ∈ (Finset.Icc 1 N).filter inA, ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) - (Real.log 2) ^ k * S * (y - x)| ≤
      C₀ * L ^ (-γ) * (Real.log 2) ^ k * S * (y - x) :=
  thm16_interval_of_grh_and_103ii hGRH prop103ii

end KcThm16
