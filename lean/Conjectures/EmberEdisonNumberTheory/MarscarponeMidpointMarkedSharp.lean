import Mathlib
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointMarkedSharp

/-
SPDX-License-Identifier: MIT
Source: https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointMarkedSharp.lean
Adapted for Goldbach Proofs.
MIT License

Copyright (c) 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp :
    ((∀ {B ε : ℝ}, 0 ≤ B → 0 < ε →
      Filter.Eventually (fun N : ℕ => Even N → ∀ (q : ℕ) [Fact q.Prime],
        MidpointWindow.eligible B N q → ∀ (r : ℕ), r.Prime → MidpointRows.modified N r →
        ∀ S ∈ (MidpointDebit.markRange N r).powersetCard 3,
        let a := (MidpointWindow.c - MidpointRows.exponent N r) * MidpointWindow.u
        let d := r * S.prod id
        ((MidpointDebit.tripleFiber N q r S).card : ℝ) ≤
          (1 + ε) * (MidpointWindow.bq N q * MidpointWindow.U N / ((d : ℝ) * a * (((MidpointWindow.theta - MidpointRows.exponent N r - 3 * ((MidpointWindow.c - MidpointRows.exponent N r) * MidpointWindow.z)) / 2) - a))))
        Filter.atTop) ∧
    (∀ {B ε : ℝ}, 0 ≤ B → 0 < ε → ∃ K : ℝ, 0 < K ∧
      Filter.Eventually (fun N : ℕ => Even N → ∀ (q : ℕ) [Fact q.Prime],
        MidpointWindow.eligible B N q → ∀ (r : ℕ), r.Prime → MidpointRows.modified N r →
        let a := (MidpointWindow.c - MidpointRows.exponent N r) * MidpointWindow.u
        (MidpointDebit.rowBase N q r).sum (fun n => ((MidpointRows.auxiliary N n r).card.choose 3 : ℝ)) ≤
          ((1 + ε) * (MidpointWindow.bq N q * MidpointWindow.U N / ((r : ℝ) * a * (((MidpointWindow.theta - MidpointRows.exponent N r - 3 * ((MidpointWindow.c - MidpointRows.exponent N r) * MidpointWindow.z)) / 2) - a)))) *
            ((Real.log (MidpointWindow.z / MidpointWindow.u) + K / Real.log N) ^ 3 / 6)) Filter.atTop)) := by
  exact ⟨fun hB hε => MidpointDebit.marked_fiber_sharp hB hε,
    fun hB hε => MidpointDebit.marked_row_cubic_upper hB hε⟩
