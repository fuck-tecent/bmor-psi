import Mathlib

open Topology

/-
The outer top in `WithTop ℕ∞` specifies real analyticity. The plateau then
forces Φ to equal one throughout ℝ, contradicting its prescribed value at 2.
Thus no test function satisfies the frozen hypotheses, independently of GRH. A
square-root window estimate for smooth test functions would require C^∞, the
coercion of the inner top of ℕ∞, and a separate arithmetic proof.
-/
theorem Conjectures.Goldbach.KcDeviationSqrtBothSignsV2 : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (d : ℕ), 2 ≤ d → ∀ (A : ℝ), 0 < A → ∀ Φ : ℝ → ℝ, (∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) → ContDiff ℝ (⊤ : WithTop ℕ∞) Φ → (∀ x : ℝ, (x < -1 ∨ 1 < x) → Φ x = 0) → (∀ x : ℝ, |x| ≤ 1/2 → Φ x = 1) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∀ (Y W : ℝ), 0 < Y → let ℓ := Real.log (3 * (M : ℝ)); let s := if d = 2 then (4 : ℝ) else (2 : ℝ) ^ ((d : ℝ) + 1) + 2; let κ := s * (2 * A + 1) + 4; Real.sqrt (M : ℝ) * ℓ ^ κ ≤ Y ^ (d : ℝ) → (2 : ℝ) ^ ((d : ℝ) + 5) * Y ^ (d : ℝ) ≤ W → W ≤ (M : ℝ) / 16 → let f := fun t : ℝ => Φ ((t - (M : ℝ) / 2) / W); let good := fun (r : ℕ) => ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) → |(∑ p ∈ Finset.range (n + 1), w p * w (n - p) * f (p : ℝ) * f ((n - p : ℕ) : ℝ)) - S n * (∫ t : ℝ, f t * f ((n : ℝ) - t))| ≤ W * ℓ ^ (-A) ∧ 15 / 16 * W ≤ ∫ t : ℝ, f t * f ((n : ℝ) - t); (((Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ ¬ good r)).card : ℝ) ≤ Y * ℓ ^ (-A)) := by
  classical
  dsimp only
  intro _ _ _ _ _ Φ _ hregular hsupport hplateau
  have local_one : Φ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact hplateau x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  have constant_one : Set.EqOn Φ (fun _ => (1 : ℝ)) Set.univ :=
    hregular.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ (0 : ℝ)) local_one
  have outside_zero := hsupport 2 (Or.inr (by norm_num))
  exact (zero_ne_one (outside_zero.symm.trans (constant_one (Set.mem_univ (2 : ℝ))))).elim
