import Mathlib

theorem Conjectures.TwinPrimes.Edge168Budget : (by
  classical
  exact
    ∀ j k l d : ℝ, 4400162947670 ≤ j → 2915417086536 ≤ k → l ≤ 843792896960 → d ≤ 3228498463789 → 14790209668 ≤ j+k-l-2*d) := by
  intro j k l d h1 h2 h3 h4
  linarith
