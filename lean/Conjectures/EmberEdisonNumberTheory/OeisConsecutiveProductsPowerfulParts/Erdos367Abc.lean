import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos935

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos367Abc.lean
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

open Filter Real Asymptotics

namespace Erdos367Abc

open AbcStatement Erdos935Abc

 
def g (r p v : ℕ) : ℕ := if r ≤ v then p ^ v else 1

lemma B_eq_prod (r n : ℕ) :
    Erdos367.B r n = ∏ p ∈ n.primeFactors, g r p (n.factorization p) := by
  unfold Erdos367.B g
  rw [Finset.prod_filter, Nat.support_factorization]

lemma B_eq_prod_of_subset (r n : ℕ) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    Erdos367.B r n = ∏ p ∈ S, g r p (n.factorization p) := by
  rw [B_eq_prod]
  apply Finset.prod_subset hS
  intro p _ hp
  have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
    (by rwa [Nat.support_factorization])
  simp [g, this]

lemma g_mul_le (r p x y : ℕ) (hp : 1 ≤ p) : g r p x * g r p y ≤ g r p (x + y) := by
  unfold g
  by_cases hx : r ≤ x <;> by_cases hy : r ≤ y
  · rw [if_pos hx, if_pos hy, if_pos (by omega), pow_add]
  · rw [if_pos hx, if_neg hy, if_pos (by omega), mul_one]
    exact Nat.pow_le_pow_right hp (by omega)
  · rw [if_neg hx, if_pos hy, if_pos (by omega), one_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · rw [if_neg hx, if_neg hy, mul_one]
    split_ifs
    · exact Nat.one_le_pow _ _ hp
    · exact le_rfl

lemma B_mul_le (r : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Erdos367.B r a * Erdos367.B r b ≤ Erdos367.B r (a * b) := by
  set S := (a * b).primeFactors
  have hSa : a.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right a b) (mul_ne_zero ha hb)
  have hSb : b.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left b a) (mul_ne_zero ha hb)
  rw [B_eq_prod_of_subset r a hSa, B_eq_prod_of_subset r b hSb, B_eq_prod r (a * b),
    ← Finset.prod_mul_distrib, Nat.factorization_mul ha hb]
  apply Finset.prod_le_prod'
  intro p hp
  simpa using g_mul_le r p (a.factorization p) (b.factorization p)
    (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma one_le_B (r n : ℕ) : 1 ≤ Erdos367.B r n := by
  rw [B_eq_prod]
  apply Finset.one_le_prod'
  intro p hp
  unfold g
  split_ifs
  · exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  · exact le_rfl

lemma prod_B_le_B_prod (r : ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) :
    ∏ m ∈ s, Erdos367.B r m ≤ Erdos367.B r (∏ m ∈ s, m) := by
  induction s using Finset.induction_on with
  | empty => simp [Erdos367.B]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ m ∈ s, m ≠ 0 := fun m hm => hs m (Finset.mem_insert_of_mem hm)
    have hprod : ∏ m ∈ s, m ≠ 0 := Finset.prod_ne_zero_iff.mpr hs'
    calc Erdos367.B r a * ∏ m ∈ s, Erdos367.B r m
        ≤ Erdos367.B r a * Erdos367.B r (∏ m ∈ s, m) := Nat.mul_le_mul_left _ (ih hs')
      _ ≤ Erdos367.B r (a * ∏ m ∈ s, m) := B_mul_le r ha hprod

 
lemma littleO_form (P : ℕ → ℕ) (hP : ∀ n, 1 ≤ P n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (P n : ℝ) < (n : ℝ) ^ (2 + ε)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  refine ⟨fun n => max 0 (Real.log (P n) / Real.log n - 2), ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff]
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall (fun n => lt_of_lt_of_le ha (le_max_left _ _)), ?_⟩
    intro a ha
    filter_upwards [h a ha, eventually_ge_atTop 2] with n hn hn2
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hlog : 0 < Real.log n := Real.log_pos hn1
    have hPpos : (0 : ℝ) < P n := by exact_mod_cast hP n
    have h1 : Real.log (P n) < (2 + a) * Real.log n := by
      have := Real.log_lt_log hPpos hn
      rwa [Real.log_rpow (by linarith)] at this
    have h2 : Real.log (P n) / Real.log n - 2 < a := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog]; linarith
    exact max_lt ha h2
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log n := Real.log_pos hn1
    have hPpos : (0 : ℝ) < P n := by exact_mod_cast hP n
    set e := max 0 (Real.log (P n) / Real.log n - 2)
    have he : Real.log (P n) / Real.log n - 2 ≤ e := le_max_right _ _
    have hkey : Real.log (P n) ≤ (2 + e) * Real.log n := by
      have : Real.log (P n) / Real.log n ≤ 2 + e := by linarith
      rwa [div_le_iff₀ hlog] at this
    calc (P n : ℝ) = Real.exp (Real.log (P n)) := (Real.exp_log hPpos).symm
      _ ≤ Real.exp (Real.log n * (2 + e)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (2 + e) := (Real.rpow_def_of_pos hn0 _).symm

lemma Ico_eq_Icc (n k : ℕ) (hk : 1 ≤ k) : Finset.Ico n (n + k) = Finset.Icc n (n + (k - 1)) := by
  ext m; simp; omega


 
theorem erdos_367_parts_i_of_abc_le_three (h : AbcInequality) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), Erdos367.B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k hk1 hk3
  apply littleO_form (fun n => ∏ m ∈ .Ico n (n + k), Erdos367.B 2 m)
  · intro n; exact Finset.one_le_prod' (fun m _ => one_le_B 2 m)
  · intro ε hε
    
    set K := max k 2 with hK
    have hK2 : 2 ≤ K := le_max_right _ _
    have hK3 : K ≤ 3 := max_le hk3 (by norm_num)
    have h935 := erdos_935_parts_i_of_abc_le_two h ε hε (K - 1) (by omega) (by omega)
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

end Erdos367Abc
