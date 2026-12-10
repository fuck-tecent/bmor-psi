import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Core

namespace KcThm12

theorem lam_frozen (ε : ℝ) (N k : ℕ) (i : Fin k) :
    lam ε N ((i : ℕ) + 1) = (7 : ℝ) ^ ((i : ℕ) : ℝ) * Real.log (N : ℝ) ^ (ε / 2) := by
  unfold lam
  simp

end KcThm12

theorem Conjectures.Goldbach.KcTargetThm12Asymptotic : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let lam := fun i : Fin k => (7 : ℝ) ^ ((i : ℕ) : ℝ) * L ^ (ε / 2);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (lam i) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam i));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  |(∑ a ∈ (Finset.Icc 1 N).filter inA, ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) - (Real.log 2) ^ k * S * (N : ℝ)| ≤
    δ * ((Real.log 2) ^ k * S * (N : ℝ))) := by
  intro hZ ε hε hε2
  obtain ⟨k₀, hk₀⟩ := KcThm12.core hZ ε hε hε2
  refine ⟨k₀, fun k hk δ hδ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hk₀ k hk δ hδ
  refine ⟨N₀, fun N hN hE => ?_⟩
  intro L lam P inA S
  have hP : P = KcThm12.Pset ε N k := by
    funext i
    apply Finset.filter_congr
    intro ℓ _
    simp only [lam, L, KcThm12.lam_frozen]
  have hA : (Finset.Icc 1 N).filter inA = KcThm12.Aset ε N k := by
    unfold KcThm12.Aset
    apply Finset.filter_congr
    intro a _
    simp only [inA, hP, KcThm12.inA]
  have h := hN₀ N hN hE
  rw [hA]
  exact h
