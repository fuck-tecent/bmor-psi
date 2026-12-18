import Mathlib

theorem Conjectures.EhMomentFrontier.EhPrincipalEnergyIdentity : (by
  classical
  exact ∀ (s : Finset ℕ) (f : ℕ → ℝ), 0 < s.card →
    let A := (s.card:ℝ)
    (A * ((∑ i ∈ s, f i^2) / A)^2) = (∑ i ∈ s, f i^2)^2 / A) := by
  classical
  intro s f hcard
  dsimp only
  have hcardR : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hcard
  have hA : (s.card : ℝ) ≠ 0 := ne_of_gt hcardR
  field_simp [hA]
