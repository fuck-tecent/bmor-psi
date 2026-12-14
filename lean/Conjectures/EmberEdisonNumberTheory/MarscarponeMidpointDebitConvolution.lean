import Mathlib
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointDebitConvolution.MidpointDebitConvolution

/-
SPDX-License-Identifier: MIT
Source: https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointDebitConvolution.lean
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

theorem Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointDebitConvolution :
    ((∀ (K : PNat × PNat → ℝ), Summable (fun d => |K d|) →
      ∀ (X Y : ℕ → ℝ), Filter.Tendsto X Filter.atTop Filter.atTop →
      Filter.Tendsto Y Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => tsum fun d : PNat × PNat => K d *
        ((harmonic (Nat.floor (X n / (d.1 : ℝ))) : ℝ) / Real.log (X n)) *
        ((harmonic (Nat.floor (Y n / (d.2 : ℝ))) : ℝ) / Real.log (Y n)))
        Filter.atTop (nhds (tsum K))) ∧
    (∀ (p U V : ℝ), 2 ≤ p →
      (1 + (U + V) / (p - 1)) * (1 - U / p) * (1 - V / p) =
        1 + (U + V - U ^ 2 - V ^ 2) / (p * (p - 1)) +
          (1 / p ^ 2 - 2 / (p * (p - 1))) * U * V +
          (U ^ 2 * V + U * V ^ 2) / (p ^ 2 * (p - 1))) ∧
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      let t : ℝ := p.val
      4 * |1 / (t * (t - 1))| + |1 / t ^ 2 - 2 / (t * (t - 1))| +
        2 * |1 / (t ^ 2 * (t - 1))|)) := by
  exact ⟨MidpointDebit.harmonic_rectangle_limit, MidpointDebit.tail_kernel_polynomial,
    MidpointDebit.summable_odd_prime_defects⟩
