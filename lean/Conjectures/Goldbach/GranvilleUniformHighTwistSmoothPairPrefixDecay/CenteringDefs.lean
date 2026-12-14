import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04

/-!
The moving pair and short exponential sums in the centering argument.
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.StridedCentering.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter

def WindowBound (f : ℕ → ℂ) (C X L : ℝ) : Prop :=
  ∀ (Y : ℝ) (D : ℕ), X / 2 ≤ Y → Y ≤ X * Real.exp (200 * L) →
    Real.exp (L ^ ((199 : ℝ) / 200)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ Real.exp (2 * L) →
    ∀ θ : ℝ,
    (∑ v ∈ Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Icc 1 D, f (v + m) *
      Complex.exp (((2 * Real.pi * θ * (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤
      C * Y * (D : ℝ) * L ^ (-((31 : ℝ) / 100))

def Dilation (f g : ℕ → ℂ) (L : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → (k : ℝ) ≤ Real.exp (102 * L) →
    ∀ m n : ℕ, 0 < m → 0 < n → f (k * m) * g (k * n) = f m * g n

noncomputable def smoothMean (f g : ℕ → ℂ) (h : ℕ) (X : ℝ) : ℂ :=
  positivePrefix (fun n => f n * g (n + h)) ⌊X⌋₊ / (X : ℂ)

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
