import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseFinish
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.FinishCount

theorem Conjectures.Goldbach.AlpogeResearchMixedPowerRarity : (by
  classical
  exact
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
     let A := (Finset.Icc 1 X).filter fun n =>
       3 ≤ ((Finset.Icc 1 n).filter fun a => ∃ b : ℕ, 0<b ∧ a.Coprime b ∧ a^2+b^3=n).card
     (A.card:ℝ) ≤ (X:ℝ)^((1:ℝ)/2+ε)) := by
  exact MixPow.finish_count MixPow.dense_contra
