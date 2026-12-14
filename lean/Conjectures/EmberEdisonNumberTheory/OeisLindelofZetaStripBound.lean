import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound.Crude

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/Crude.lean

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

theorem Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound :
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ s.im →
      ‖riemannZeta s‖ ≤ C * (s.im + 5)) := by
  exact LindelofRH.zeta_crude
