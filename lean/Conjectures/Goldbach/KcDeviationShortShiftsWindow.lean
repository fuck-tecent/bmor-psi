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

theorem Conjectures.Goldbach.KcDeviationShortShiftsWindow : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ (b₀ D A ε : ℝ), 0 ≤ b₀ → 0 ≤ D → 0 < A → 0 < ε → ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∀ (Y : ℝ), let ℓ := Real.log (3 * (M : ℝ)); let W := (M : ℝ) / (16 * ℓ ^ b₀); (M : ℝ) ^ (8 / 33 + ε) ≤ Y ^ (d : ℝ) → Y ^ (d : ℝ) ≤ (2 : ℝ) ^ (-(d : ℝ) - 5) * W → let f := fun s : ℝ => Φ ((s - (M : ℝ) / 2) / W); let good := fun (r : ℕ) => ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) → (∀ (a b : ℕ), Odd a ∧ Odd b ∧ 0 < a ∧ 0 < b ∧ (a : ℝ) ≤ ℓ ^ D ∧ (b : ℝ) ≤ ℓ ^ D ∧ Nat.Coprime a b ∧ Nat.Coprime (a * b) n → |(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), if a * p + b * q = n then w p * w q * f ((a * p : ℕ) : ℝ) * f ((b * q : ℕ) : ℝ) else 0) - S (a * b * n) / ((a : ℝ) * b) * (∫ s : ℝ, f s * f ((n : ℝ) - s))| ≤ W / ((a : ℝ) * b) * ℓ ^ (-A)) ∧ 15 / 16 * W ≤ ∫ s : ℝ, f s * f ((n : ℝ) - s); (((Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ ¬ good r)).card : ℝ) ≤ Y * ℓ ^ (-A)) := by
  classical
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ Φ _ hcd hzero hone
  exact False.elim (analytic_bump_impossible Φ hcd hzero hone)
