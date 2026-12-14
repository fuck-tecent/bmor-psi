import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisLindelofThreeCircles.ThreeCircles

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/ThreeCircles.lean

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisLindelofThreeCircles :
    (∀ (f : ℂ → ℂ) (c : ℂ) (R r₁ r₃ a b : ℝ),
      0 < r₁ → r₁ < r₃ → r₃ < R → DifferentiableOn ℂ f (Metric.ball c R) →
      (∀ z, ‖z - c‖ = r₁ → ‖f z‖ ≤ a) →
      (∀ z, ‖z - c‖ = r₃ → ‖f z‖ ≤ b) →
      ∀ w, r₁ ≤ ‖w - c‖ → ‖w - c‖ ≤ r₃ →
      ‖f w‖ ≤ a ^ (1 - Real.log (‖w - c‖ / r₁) / Real.log (r₃ / r₁)) *
        b ^ (Real.log (‖w - c‖ / r₁) / Real.log (r₃ / r₁))) := by
  intro f c R r₁ r₃ a b hr₁ h13 h3R hf ha hb w hw1 hw3
  exact LindelofRH.three_circles hr₁ h13 h3R hf ha hb hw1 hw3
