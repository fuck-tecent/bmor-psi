import Mathlib

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/Erdos373Abc/Bridge.lean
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

namespace ABC


 
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

namespace AbcConsequences


 
def AbcConjecture : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

 
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma naturalRadical_eq_radical (m : ℕ) : naturalRadical m = ABC.radical m := rfl

lemma naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

 
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)


 
def AbcConstants (T : ℕ → ℕ) : Prop :=
  (∀ n, 0 < T n) ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (T n : ℕ)

lemma coprime_triple {a b : ℕ} (h : a.Coprime b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr h
  have hbc : b.Coprime (a + b) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst hx <;> subst hy <;>
    first
    | exact absurd rfl hxy
    | exact h
    | exact h.symm
    | exact hac
    | exact hac.symm
    | exact hbc
    | exact hbc.symm


 
theorem exists_const (habc : AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ NaturalInequalityAt ε K := by
  have hfin := habc ε hε
  set S := {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c} with hS
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t ∈ S, t.2.2 ≤ M :=
    ⟨hfin.toFinset.sup (fun t => t.2.2), fun t ht =>
      Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) (hfin.mem_toFinset.mpr ht)⟩
  refine ⟨M + 1, Nat.succ_pos M, fun a b c ha hb hab hsum => ?_⟩
  have hc : 0 < c := by omega
  have hK : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hrad1 : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := by
    exact_mod_cast naturalRadical_pos _
  have hpow1 : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hrad1 (by linarith)
  by_cases hmem : (a, b, c) ∈ S
  · have hcM : (c : ℝ) ≤ M := by exact_mod_cast hM _ hmem
    have hM1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hM1] at hK ⊢
    nlinarith
  · have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      subst hsum
      exact coprime_triple hab
    have hnot : ¬ ((ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c) :=
      fun hlt => hmem ⟨ha, hb, hc, hpair, hsum, hlt⟩
    have hle : (c : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by
      rw [naturalRadical_eq_radical]
      exact le_of_not_gt hnot
    nlinarith

 
theorem exists_abcConstants (habc : AbcConjecture) : ∃ T : ℕ → ℕ, AbcConstants T := by
  have h : ∀ n : ℕ, ∃ K : ℕ, 0 < K ∧ NaturalInequalityAt (1 / (n + 1)) K := fun n =>
    exists_const habc _ (by positivity)
  choose T hTpos hT using h
  exact ⟨T, hTpos, hT⟩

end AbcConsequences
