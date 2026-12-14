import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeReciprocalWindow.GoldbachPrimeReciprocalWindow

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierPrimeReciprocalWindow :
    (by
  classical
  exact ∀ α β : ℝ, 0 < α → α < β →
    Filter.Tendsto (fun Y : ℕ =>
      ∑ p ∈ (Finset.Ioc ⌊(Y : ℝ)^α⌋₊ ⌊(Y : ℝ)^β⌋₊).filter Nat.Prime, 1 / (p : ℝ))
      Filter.atTop (nhds (Real.log (β / α)))) := by
  intro α β hα hab
  exact GoldbachBridge.RoughReflection.prime_reciprocal_window_tendsto hα hab
