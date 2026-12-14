import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiLocalMellinFourierMoment.DirichletL.Mellin.LogProfiles

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/DirichletL/Mellin/LogProfiles.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.OaiLocalMellinFourierMoment :
    (∀ (g : SchwartzMap ℝ ℂ) (J : ℕ) (S C : ℝ),
      let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
      let p := μ.integrablePower
      let V : ℝ := (2 : ℝ) ^ p * MeasureTheory.integral μ (fun t : ℝ => (1 + ‖t‖) ^ (-(p : ℝ)))
      let B := fun j : ℕ => V * (V * C + (2 : ℝ) ^ (j + p) * (j + p + 1) * V * C)
      let b : SchwartzMap ℝ ℂ := FourierTransform.fourier g
      0 ≤ S → 0 ≤ C →
      (∀ i ≤ J + p, S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ p i) g) ≤ C) →
      S * MeasureTheory.integral μ (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) ≤
        (2 : ℝ) ^ J * (B 0 + B J)) := by
  intro g J S C
  dsimp only
  intro hS hC hsource
  exact OAI.FourierBridge.uniform_fourier_one_plus_moment g J S C hS hC hsource
