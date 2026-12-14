import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.Definitions

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/OpenAIAbcBridge.lean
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

namespace OpenAIAbcBridge

 
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

 
def OAIStatement : Prop := ∀ (ε : ℝ) (hε : 0 < ε), ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

 
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

 
def AbcWeak : Prop := ∀ n : ℕ, ∃ T : ℕ, 0 < T ∧ NaturalInequalityAt (1 / (n + 1)) T

lemma radical_eq (m : ℕ) : radical m = naturalRadical m := rfl

lemma pairwise_of_coprime {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime c := by
    subst habc; simpa [Nat.coprime_add_self_right, Nat.Coprime] using
      (Nat.coprime_add_self_right).2 hab
  have hbc : b.Coprime c := by
    subst habc; simpa [add_comm, Nat.Coprime] using (Nat.coprime_add_self_right).2 hab.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | assumption | exact Nat.Coprime.symm (by assumption)

theorem abcWeak_of_oai (h : OAIStatement) : AbcWeak := by
  intro n
  obtain ⟨K, hK⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨⌈K⌉₊ + 1, Nat.succ_pos _, ?_⟩
  intro a b c ha hb hcop habc
  have hc : 0 < c := by omega
  have h1 := hK a b c ha hb hc (pairwise_of_coprime hcop habc) habc
  have hKle : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil K]
  have hr : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by positivity
  rw [radical_eq] at h1
  have : (c : ℝ) < ((⌈K⌉₊ + 1 : ℕ) : ℝ) * (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hKle hr)
  simpa using this.le

end OpenAIAbcBridge

namespace OpenAIAbcBridge

theorem platformWeak : AbcWeak :=
  abcWeak_of_oai Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

theorem platformWeakStatement : AbcInequalityRationals.WeakStatement :=
  platformWeak

end OpenAIAbcBridge
