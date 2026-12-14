import Mathlib
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows.MidpointDebit

/-
SPDX-License-Identifier: MIT
Source: https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointDebit.lean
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

theorem Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows :
    (∃ K : ℝ, 0 < K ∧ Filter.Eventually (fun N : ℕ => ∀ (r : ℕ) (s : Finset ℕ),
      let t := Real.log (r : ℝ) / Real.log (N : ℝ)
      (49 / 500 : ℝ) ≤ t ∧ t ≤ (297 / 800 : ℝ) / 2 →
      (∀ p : ℕ, p ∈ s ↔ p ≤ N ∧ p.Prime ∧
        (N : ℝ) ^ ((297 / 800 - t) * (37 / 120)) ≤ (p : ℝ) ∧
        (p : ℝ) < (N : ℝ) ^ ((297 / 800 - t) * (43 / 120))) →
      (s.powersetCard 3).sum (fun S => S.prod (fun p => 1 / (p : ℝ))) ≤
        (Real.log ((43 / 120 : ℝ) / (37 / 120 : ℝ)) + K / Real.log (N : ℝ)) ^ 3 / 6)
      Filter.atTop) := by
  obtain ⟨K, hK, hbound⟩ := MidpointDebit.triple_reciprocal_bound
  refine ⟨K, hK, hbound.mono ?_⟩
  intro N hN r s t hr hs
  dsimp only [t] at hr hs
  have he : s = MidpointDebit.markRange N r := by
    ext p
    rw [MidpointDebit.markRange, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    simpa only [MidpointRows.aCut, MidpointRows.wCut, MidpointRows.exponent, MidpointWindow.c,
      MidpointWindow.u, MidpointWindow.z] using hs p
  have hr' : MidpointRows.modified N r := by
    simpa only [MidpointRows.modified, MidpointRows.x₀, MidpointRows.exponent, MidpointWindow.c] using hr
  rw [he]
  simpa only [MidpointWindow.u, MidpointWindow.z] using hN r hr'
