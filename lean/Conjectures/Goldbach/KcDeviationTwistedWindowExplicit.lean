import Mathlib

open Topology

private lemma analytic_bump_impossible (Φ : ℝ → ℝ)
    (hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) Φ)
    (hzero : ∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0)
    (hone : ∀ x : ℝ, |x| ≤ 1 / 2 → Φ x = 1) : False := by
  have han : AnalyticOnNhd ℝ Φ Set.univ := hcd.analyticOnNhd
  have hev : Φ =ᶠ[𝓝 (2 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with x hx
    exact hzero x (Or.inr hx)
  have hall : Set.EqOn Φ 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (2 : ℝ)) hev
  have h0 : Φ 0 = 0 := hall (Set.mem_univ 0)
  have h1 : Φ 0 = 1 := hone 0 (by norm_num)
  linarith

theorem Conjectures.Goldbach.KcDeviationTwistedWindowExplicit : (by
  classical
  exact
    ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → ∃ C : ℝ, 0 < C ∧ ∀ (x W η : ℝ), 4 ≤ x → 1 ≤ W → W ≤ x / 2 → |η| ≤ 1 / 2 → ∀ (f : ℕ), 1 ≤ f → (f : ℝ) ≤ x → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ‖(∑ n ∈ Finset.range (Nat.floor (3 * x / 2) + 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod f) * (Φ (((n : ℝ) - x) / W) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (n : ℂ))) - (if f = 1 then (1 : ℂ) else 0) * (∫ t : ℝ, (Φ ((t - x) / W) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ)))‖ ≤ C * Real.sqrt x * (1 + |η| * W ^ 2 / x) * Real.log (3 * x)) := by
  classical
  intro Φ hB hcd hzero hone
  exact False.elim (analytic_bump_impossible Φ hcd hzero hone)
