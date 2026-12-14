import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos367Abc
import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos935All

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos367All.lean
Adapted for Goldbach.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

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

open Filter AbcStatement Erdos367Abc

namespace Erdos367All

theorem erdos_367_parts_i_of_abc (h : AbcInequality) :
    ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), Erdos367.B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k hk1
  apply littleO_form (fun n => ∏ m ∈ .Ico n (n + k), Erdos367.B 2 m)
  · intro n; exact Finset.one_le_prod' (fun m _ => one_le_B 2 m)
  · intro ε hε
    set K := max k 2 with hK
    have hK2 : 2 ≤ K := le_max_right _ _
    have h935 := Erdos935All.erdos_935_parts_i_of_abc h ε hε (K - 1) (by omega)
    filter_upwards [h935, eventually_ge_atTop 1] with n hn hn1
    have hsub : Finset.Ico n (n + k) ⊆ Finset.Ico n (n + K) :=
      Finset.Ico_subset_Ico_right (by omega)
    have step1 : ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m ≤
        ∏ m ∈ Finset.Ico n (n + K), Erdos367.B 2 m :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub (fun m _ _ => one_le_B 2 m)
    have step2 : ∏ m ∈ Finset.Ico n (n + K), Erdos367.B 2 m ≤
        Erdos367.B 2 (∏ m ∈ Finset.Ico n (n + K), m) :=
      prod_B_le_B_prod 2 _ (fun m hm => by
        have := (Finset.mem_Ico.mp hm).1; omega)
    have hIcc : ∏ m ∈ Finset.Ico n (n + K), m = ∏ m ∈ Finset.Icc n (n + (K - 1)), m := by
      rw [Ico_eq_Icc n K (by omega)]
    rw [hIcc] at step2
    have hle : ((∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m : ℕ) : ℝ) ≤
        ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (K - 1)), m) : ℕ) : ℝ) := by
      exact_mod_cast step1.trans step2
    exact lt_of_le_of_lt hle hn

end Erdos367All
