import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.TraceConclusion
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.HeckeFinal

/-
The cubic trace is computed in the Eisenstein ring. Lattice bounds give a
power saving for arbitrary additive twists of the ideal coefficients.
For prime coefficients the minor arcs use a bilinear decomposition, and
the major arcs use nonvanishing for finite-period ideal characters.

P000 through P093 adapt the short zero-free-region argument of OpenAI Math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a, via the extraction by
Zhang-Liao at 8bcf392d0ddc241a87fc8c3371273af704638f9b. Apache 2.0.
The Hecke modules extend the argument from Dirichlet twists to periodic
weights on principal ideals, including the local factors at the modulus.
-/

theorem Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving : (by
  classical
  exact
    let D : ℕ → ℝ := fun p =>
      if p.Prime ∧ 3 < p ∧ p % 3 = 1 then
        if ∃ u : ℕ, u < p ∧ (u ^ (3 : ℕ)) % p = 2 then
          -(2 / 3 : ℝ) * Real.log (p : ℝ)
        else (1 / 3 : ℝ) * Real.log (p : ℝ)
      else 0
    let T : ℕ → ℝ → ℂ := fun X a =>
      ∑ p ∈ Finset.range (X + 1),
        (D p : ℂ) * Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, ‖T X a‖ ≤ C * Real.rpow (X : ℝ) (1 - η)) := by
  exact CubicTrace.of_short_hecke @OAI.shortHecke_nonvanishing
