import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Final
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.SupOfStrong

theorem Conjectures.Goldbach.KcTargetThm114SupShortIntervals : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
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
        C₀ * L ^ (-γ) * Real.sqrt l * (Pp * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4)) := by
  exact KcThm114.sup_of_strong KcThm114.supStrong
