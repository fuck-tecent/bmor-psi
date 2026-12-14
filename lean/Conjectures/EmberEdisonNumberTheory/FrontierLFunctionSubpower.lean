import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierLFunctionSubpower.Goldbach.DoubleSieve5LFunction

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierLFunctionSubpower :
    (∀ (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) (κ ε : ℝ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε),
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 + κ ≤ s.re → s.re ≤ 2 → (χ ≠ 1 ∨ 1 / 10 ≤ ‖s - 1‖) →
      ‖χ.LFunction s‖ ≤ C * ((q : ℝ) * (|s.im| + 2)) ^ ε) := by
  exact Goldbach.ds5_lfunction_subpower
