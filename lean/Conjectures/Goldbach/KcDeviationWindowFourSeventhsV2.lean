import Mathlib

open Topology

theorem Conjectures.Goldbach.KcDeviationWindowFourSeventhsV2 : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ (A ε : ℝ), 0 < A → 0 < ε → ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → let ℓ := Real.log (3 * (M : ℝ)); let W := (M : ℝ) ^ ((4 : ℝ) / 7) / 2; let Y := ((2 : ℝ) ^ (-(d : ℝ) - 5) * W) ^ (1 / (d : ℝ)); let f := fun s : ℝ => Φ ((s - (M : ℝ) / 2) / W); let Vf := fun n : ℕ => ∫ s : ℝ, f s * f ((n : ℝ) - s); let good := fun (r : ℕ) => ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) → (2475 / 10000 - ε) * S n * Vf n ≤ ∑ p ∈ Finset.range (n + 1), w p * w (n - p) * f (p : ℝ) * f ((n - p : ℕ) : ℝ) ∧ (∑ p ∈ Finset.range (n + 1), w p * w (n - p) * f (p : ℝ) * f ((n - p : ℕ) : ℝ)) ≤ (23432 / 10000 + ε) * S n * Vf n ∧ 15 / 16 * W ≤ Vf n; (((Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ ¬ good r)).card : ℝ) ≤ Y * ℓ ^ (-A)) := by
  classical
  dsimp only
  intro d hd A ε hA hε Φ hbounds hreg hout hone
  have vanishes : Φ =ᶠ[𝓝 (2 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
    exact hout t (Or.inr ht)
  have everywhere : Set.EqOn Φ 0 Set.univ :=
    hreg.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (2 : ℝ)) vanishes
  have hzero : Φ 0 = 0 := everywhere (Set.mem_univ 0)
  have hunit : Φ 0 = 1 := hone 0 (by norm_num)
  exact (zero_ne_one (hzero.symm.trans hunit)).elim
