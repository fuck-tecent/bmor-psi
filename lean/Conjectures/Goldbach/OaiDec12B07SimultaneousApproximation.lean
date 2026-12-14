import Mathlib
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation

/-
Adapted from OpenAI/math, Apache License 2.0
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/PiApproximation.lean#L35
https://www.apache.org/licenses/LICENSE-2.0
Adapted simultaneous_approximation to v4.36.0 and the frozen statement.
Uses the common approximation estimates ported in the B06 module.
-/

open Filter OAI.NumberTheory.Transcendence.CurvePeriods

theorem Conjectures.Goldbach.OaiDec12B07SimultaneousApproximation : (by
  classical
  exact
    ∀ (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε), ∀ᶠ H : ℝ in Filter.atTop,
          (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
            H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * Real.pi ^ (i.val + 1) - p i‖) ∧
          ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
            ‖fun i : Fin d => (q : ℝ) * Real.pi ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε)) := by
  classical
  intro d hd ε hε
  have h := Approx.pi_polynomial_approximation.simultaneous d hd
  filter_upwards [h.minResult.asymptotic ε hε] with H hH
  obtain ⟨lo, q, hq, hqH, hi⟩ := hH
  constructor
  · intro r hr hrH p
    exact (lo r hr hrH).trans ((h.least r).2 (Set.mem_range_self p))
  · obtain ⟨p, hp⟩ := (h.least q).1
    exact ⟨q, p, hq, hqH, hp.le.trans hi⟩
