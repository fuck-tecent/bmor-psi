import Mathlib

theorem Conjectures.Goldbach.OaiDec12C09SelfSmulDlog : (by
  classical
  exact
    ∀ (k : Type) {K : Type} [Field k] [Field K] [Algebra k K],
    let D := fun x : K => x⁻¹ • KaehlerDifferential.D k K x
    ∀ (x : K), x • D x = KaehlerDifferential.D k K x) := by
  intro k K _ _ _
  dsimp only
  intro x
  by_cases hx : x = 0
  · simp [hx]
  exact smul_inv_smul₀ hx _
