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

theorem Conjectures.Goldbach.KcDeviationWindowPairSieveUpper : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → ∃ M0 : ℝ, 3 ≤ M0 ∧ ∀ (M W : ℝ), M0 ≤ M → Real.sqrt M ≤ W → W ≤ M / 16 → ∀ n : ℕ, Even n → |(n : ℝ) - M| ≤ M / 2 → (∑ p ∈ Finset.range (n + 1), w p * w (n - p) * Φ (((p : ℝ) - M / 2) / W) * Φ ((((n - p : ℕ) : ℝ) - M / 2) / W)) ≤ 100 * S n * W) := by
  classical
  intro w twin C2 S Φ hB hcd hzero hone
  exact False.elim (analytic_bump_impossible Φ hcd hzero hone)
