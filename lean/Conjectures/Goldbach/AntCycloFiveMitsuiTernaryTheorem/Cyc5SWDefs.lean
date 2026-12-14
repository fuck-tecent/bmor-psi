import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL2

/-!
# Shared Interfaces for Pillar 3 Final Assembly

Defines `SiegelLowerProp` (real quadratic unit-trivial lower bound at `s = 1`) and
`HeckeLogDerivStripProp` (uniform zero-free strip logarithmic-derivative bounds for
3-parameter Hecke L-functions in `Cyc5`), decoupling `Cyc5ZeroFree`, `Cyc5GrossenSW`,
and `Cyc5Siegel`.
-/

namespace Cyc5Mitsui

open Complex Real

/-- Siegel's lower bound at `s = 1` for real non-principal unit-trivial quadratic
characters modulo `q` in `Cyc5`. -/
def SiegelLowerProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q),
      χ ≠ 1 → χ ^ 2 = 1 →
      (∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) →
      c / (q : ℝ) ^ ε ≤ ‖hecke_LFunction q χ 0 0 0 1‖

/-- Uniform logarithmic-derivative analyticity and polynomial-in-`q^ε (log Q)` upper bounds
in a strip `[1 - η, 2] × [-T, T]` for every 3-parameter Hecke L-function. -/
def HeckeLogDerivStripProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c_eta C_B : ℝ, 0 < c_eta ∧ 0 < C_B ∧ ∃ D : ℕ,
    ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (T : ℝ),
      2 ≤ T →
      let Q : ℝ := max 4 ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))
      let eta : ℝ := min (1 / 16 : ℝ) (c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2))
      if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then
        let G : ℂ → ℂ := fun s => -(deriv (hecke_LFunction_mul_sub_one q) s /
          hecke_LFunction_mul_sub_one q s)
        DifferentiableOn ℂ G {s : ℂ | 1 - eta ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} ∧
        ∀ s : ℂ, 1 - eta ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
          ‖G s‖ ≤ C_B * (q : ℝ) ^ ε * (Real.log Q) ^ D
      else
        let F : ℂ → ℂ := fun s => -(deriv (hecke_LFunction q χ m k1 k2) s /
          hecke_LFunction q χ m k1 k2 s)
        DifferentiableOn ℂ F {s : ℂ | 1 - eta ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} ∧
        ∀ s : ℂ, 1 - eta ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
          ‖F s‖ ≤ C_B * (q : ℝ) ^ ε * (Real.log Q) ^ D

end Cyc5Mitsui
