import Mathlib
import Main
import Conjectures.Goldbach.KcTargetThm12Existence.FrozenChecked
import Conjectures.Goldbach.KcTargetThm12Existence.KcTargetLem23CharacterSumsV2
import Conjectures.Goldbach.KcTargetThm12Existence.KcTargetLem25SmallCharacters

/- Karalis–Cleveland, A Bilinear Estimate at a Goldbach Target v4, §17
and Appendix C. Reused Goldbach-Proofs modules retain their theorem
names and are credited in their source headers. -/

theorem Conjectures.Goldbach.KcTargetThm12Existence : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ ε : ℝ, 0 < ε → ε < 1 / 9 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧
    (∀ i : Fin 7, Nat.Prime (r i) ∧ ¬ (r i ∣ N) ∧
      Real.exp ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (ε / 2)) < (r i : ℝ) ∧
      (r i : ℝ) ≤ Real.exp (2 * ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (ε / 2)))) ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ Real.exp ((Real.log (N : ℝ)) ^ ε) ∧
    N = p + (∏ i : Fin 7, r i) * q) := by
  have hGRH : Goldbach.GRH := fun q _ χ s hs0 hs1 hzero =>
    LFunction_eq_zero_re q χ s hs0 hs1 hzero
  exact KcSieveInterior.frozen_checked hGRH riemannHypothesis
    Conjectures.Goldbach.KcTargetLem23CharacterSumsV2
    Conjectures.Goldbach.KcTargetLem25SmallCharacters
