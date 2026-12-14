import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangVanDerCorput.AnalyticNumberTheory.ExponentialSums.VanDerCorput

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangVanDerCorput :
    (∀ (f d : ℝ → ℝ) (a b : ℕ) (m : ℤ) (θ : ℝ), a ≤ b → 0 < θ → θ ≤ 1 / 2 →
      (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (d t) t) →
      (MonotoneOn d (Set.Icc (a : ℝ) (b : ℝ)) ∨ AntitoneOn d (Set.Icc (a : ℝ) (b : ℝ))) →
      (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), (m : ℝ) + θ ≤ d t ∧ d t ≤ (m : ℝ) + 1 - θ) →
      ‖(Finset.Icc a b).sum (fun n => Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I))‖ ≤ 2 / θ) := by
  intro f d a b m θ hab hθ hθ' hD hmono hband
  exact LixiangAnalyticNumberTheory.ExponentialSums.vanDerCorput_first_deriv_mod_one hab hθ hθ' hD hmono hband
