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

theorem Conjectures.Goldbach.KcDeviationPrescribedWindow : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ (A : ℝ), 0 < A → ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∀ (a W Y : ℝ), let ℓ := Real.log (3 * (M : ℝ)); let s := if d = 2 then (4 : ℝ) else (2 : ℝ) ^ ((d : ℝ) + 1) + 2; let U := s * (A + 1 / 2) + 1; let κ := 2 * s * (2 * A + 1) + 2; let κ₁ := 3 / 2 * U + A + 3; Real.sqrt (M : ℝ) * ℓ ^ κ₁ ≤ W → W ≤ (M : ℝ) / 16 → 2 * W ≤ a → a ≤ (M : ℝ) / 2 → 2 ≤ Y → (a / W) ^ 2 * ℓ ^ κ * (Real.log (2 * Y)) ^ 3 ≤ Y ^ (d : ℝ) → Y ^ (d : ℝ) ≤ (2 : ℝ) ^ (-(d : ℝ) - 5) * W → let good := fun (r : ℕ) => ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) → |(∑ p ∈ Finset.range (n + 1), w p * w (n - p) * Φ (((p : ℝ) - a) / W)) - S n * W * (∫ y : ℝ, Φ y)| ≤ W * ℓ ^ (-A) ∧ 1 ≤ ∫ y : ℝ, Φ y; (((Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ ¬ good r)).card : ℝ) ≤ Y * ℓ ^ (-A)) := by
  classical
  dsimp only
  intro _ _ _ _ Φ _ hcd hzero hone
  exact False.elim (analytic_bump_impossible Φ hcd hzero hone)
