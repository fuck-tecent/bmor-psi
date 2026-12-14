import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProgressionWindow.ProgressionPrimeIntervals
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProgressionWindow.ShortGoldbachDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source ProgressionGoldbachDensity (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace GoldbachBridge.RoughReflection

open Finset Filter
open scoped Classical

noncomputable def progressionPairPrimes (q a : ℕ) (δ : ℝ) (X : ℕ) : Finset ℕ :=
  (shortPairPrimes δ X).filter (fun p => p ≡ a [MOD q])

end GoldbachBridge.RoughReflection
