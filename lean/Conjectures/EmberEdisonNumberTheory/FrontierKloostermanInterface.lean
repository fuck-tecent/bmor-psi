import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface.Goldbach.DoubleSieve7PublishedBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface :
    (∀ (q : ℕ) [NeZero q],
      let S : ZMod q → ZMod q → ℂ := fun a b =>
        ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))
      ∀ a b : ZMod q, S a b = S b a ∧
        ∀ u : (ZMod q)ˣ, S (a * (u : ZMod q)) (b * (↑u⁻¹ : ZMod q)) = S a b) := by
  intro q _ S a b
  exact ⟨Goldbach.Kloosterman.sum_swap a b, Goldbach.Kloosterman.sum_scale a b⟩

namespace Goldbach.DS7

theorem publishedKloostermanBound_proved : PublishedKloostermanBound := by
  intro ω hω hs ε hε
  exact Conjectures.Goldbach.BlueKloostermanModulationV2 ω (contDiff_infty.mp hω) hs ε hε

end Goldbach.DS7
