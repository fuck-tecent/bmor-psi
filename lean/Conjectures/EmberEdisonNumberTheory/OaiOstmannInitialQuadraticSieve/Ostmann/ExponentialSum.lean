import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ExponentialSum.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

noncomputable def normalizedExpSum (s : Finset ℕ) (t : ℝ) : ℂ :=
  (∑ n ∈ s, Complex.exp (2 * Real.pi * Complex.I * n * t)) / (s.card : ℂ)

end Ostmann

end OAI
