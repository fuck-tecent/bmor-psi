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

theorem Conjectures.Goldbach.KcDeviationWindowSingleLog : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → (∃ (C D c C₀ : ℝ), 1 ≤ C ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ C₀ ∧ ∀ (M : ℕ), Even M → C₀ ≤ (M : ℝ) → let ℓ := Real.log (3 * (M : ℝ)); let W := C * Real.sqrt ((M : ℝ) * ℓ); let Y := (W / D) ^ (1 / (d : ℝ)); let f := fun s : ℝ => Φ ((s - (M : ℝ) / 2) / W); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); let good := fun (ν : ℤ) (r : ℕ) => let n : ℕ := if ν = 1 then M + 2 * r ^ d else M - 2 * r ^ d; c * W ≤ ∑ p ∈ Finset.range (n + 1), w p * w (n - p) * f (p : ℝ) * f ((n - p : ℕ) : ℝ); c * Y / Real.log Y ≤ ((prs.filter (fun r : ℕ => good 1 r)).card : ℝ) ∧ c * Y / Real.log Y ≤ ((prs.filter (fun r : ℕ => good (-1) r)).card : ℝ)) ∧ (∀ (hE wE : ℝ), hE < wE → 2 < wE + hE → ∃ (c C₀ : ℝ), 0 < c ∧ 1 ≤ C₀ ∧ ∀ (M : ℕ), Even M → C₀ ≤ (M : ℝ) → let ℓ := Real.log (3 * (M : ℝ)); let W := Real.sqrt (M : ℝ) * ℓ ^ wE; let Y := (Real.sqrt (M : ℝ) * ℓ ^ hE) ^ (1 / (d : ℝ)); let f := fun s : ℝ => Φ ((s - (M : ℝ) / 2) / W); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); let good := fun (ν : ℤ) (r : ℕ) => let n : ℕ := if ν = 1 then M + 2 * r ^ d else M - 2 * r ^ d; c * W ≤ ∑ p ∈ Finset.range (n + 1), w p * w (n - p) * f (p : ℝ) * f ((n - p : ℕ) : ℝ); c * Y / Real.log Y ≤ ((prs.filter (fun r : ℕ => good 1 r)).card : ℝ) ∧ c * Y / Real.log Y ≤ ((prs.filter (fun r : ℕ => good (-1) r)).card : ℝ))) := by
  classical
  dsimp only
  intro _ _ Φ _ hcd hzero hone
  exact False.elim (analytic_bump_impossible Φ hcd hzero hone)
