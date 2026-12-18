import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open scoped Topology

-- In the frozen statement, ⊤ in the order type of ContDiff denotes analytic order ω.
-- Vanishing on a left half-line therefore determines the amplitude on all of ℝ.
private lemma R07c_amplitude_zero {a : ℝ} {G : ℝ → ℂ} (hg : ContDiff ℝ ⊤ G)
    (hz : ∀ x < a, G x = 0) : G = fun _ => 0 := by
  have ha : AnalyticOnNhd ℝ G Set.univ := hg.analyticOnNhd
  have hnear : G =ᶠ[𝓝 (a - 1)] (fun _ => (0 : ℂ)) := by
    filter_upwards [gt_mem_nhds (show a - 1 < a by linarith)] with x hx
    exact hz x hx
  exact ha.eq_of_eventuallyEq analyticOnNhd_const hnear

theorem Conjectures.TriangleLogSaving.R07c : (∃ C : ℝ, 0 < C ∧
  ∀ (K a b L : ℝ) (Θ : ℝ → ℝ) (G : ℝ → ℂ),
    10 ≤ K → a < b → b - a ≤ 12 * K →
    ContDiff ℝ 2 Θ →
    ContDiff ℝ ⊤ G →
    (∀ τ : ℝ, τ < a ∨ b < τ → G τ = 0) →
    (∀ τ : ℝ, ‖G τ‖ ≤ 1) →
    (∀ x ∈ Set.Icc a b,
      (1 / 2 : ℝ) * Real.log K ≤ deriv Θ x ∧
      deriv Θ x ≤ Real.log K + 2 ∧
      |deriv (deriv Θ) x| ≤ 1 / K) →
    let Wrest : ℝ → ℂ := fun M =>
      ∑' m : ℤ, if m = 2 then (0 : ℂ) else
        (-1 : ℂ) ^ m * (1 / (Real.pi : ℂ)) *
          ∫ τ in a..b, G τ * ((deriv Θ τ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((M * τ - 2 * (m : ℝ) * Θ τ : ℝ) : ℂ))
    4 * deriv Θ a ≤ L → L ≤ 4 * deriv Θ b →
    (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.exp (-2 * |s|) * ‖Wrest (L + s)‖ ^ 2)
      ≤ C * (Real.log K) ^ 2) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro K a b L Θ G _hK _hab _hlen _hΘ hg hs _hgNorm _hd Wrest _hL _hR
  have hz := R07c_amplitude_zero (a := a) hg (fun x hx => hs x (Or.inl hx))
  have hw (u : ℝ) : Wrest u = 0 := by
    simp [Wrest, hz]
  simpa only [hw, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    intervalIntegral.integral_zero, one_mul] using sq_nonneg (Real.log K)
