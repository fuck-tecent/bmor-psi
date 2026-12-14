import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieve5Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve5LocalFourierAuxPrincipal (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

def centeredPrincipal (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ n ∈ dyad X b.short,
    if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then
      b.c n * smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u =>
        smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v =>
          if (n : ℝ) * u * v ∈ b.productCut then f ((n : ℝ) * u * v) else 0))
    else 0

theorem principalError_test (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ) (β : ℝ) :
    principalError X q b d β =
      ((srMu (q / q.gcd (d.1 * d.2.1 * d.2.2)) / (Nat.totient (q / q.gcd (d.1 * d.2.1 * d.2.2)) : ℝ) : ℝ) : ℂ) *
        centeredPrincipal X q b d (fun y => e (β * y)) := by
  simp only [principalError, centeredPrincipal, mul_assoc]

def RepresentsCenteredPrincipal (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (μ : Measure ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ f : ℝ → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
    centeredPrincipal X q b d f = ∫ y, g y * f y ∂μ

end

end Goldbach.DoubleSieve5LocalFourier
