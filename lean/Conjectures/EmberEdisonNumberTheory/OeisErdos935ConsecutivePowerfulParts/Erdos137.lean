import Conjectures.EmberEdisonNumberTheory.OeisErdos935ConsecutivePowerfulParts.Erdos935All

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos137.lean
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

open Filter

namespace Nat

 
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

 
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos137Abc

open AbcStatement

 
lemma B_two_eq_self_of_powerful {M : ℕ} (hM : M ≠ 0) (hP : M.Powerful) :
    Erdos367.B 2 M = M := by
  have hsupp : M.factorization.support = M.primeFactors := Nat.support_factorization M
  unfold Erdos367.B
  rw [Finset.filter_true_of_mem]
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM]
    rfl
  · intro p hp
    rw [hsupp] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ 2 ∣ M := hP p hp
    exact (hpp.pow_dvd_iff_le_factorization hM).1 hdvd

 
lemma Ioc_eq_Icc (n k : ℕ) (hk : 1 ≤ k) :
    Finset.Ioc n (n + k) = Finset.Icc (n + 1) ((n + 1) + (k - 1)) := by
  ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

 
lemma pow_le_prod (m ℓ : ℕ) : m ^ (ℓ + 1) ≤ ∏ x ∈ Finset.Icc m (m + ℓ), x := by
  have hcard : (Finset.Icc m (m + ℓ)).card = ℓ + 1 := by simp; omega
  calc m ^ (ℓ + 1) = ∏ _x ∈ Finset.Icc m (m + ℓ), m := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ x ∈ Finset.Icc m (m + ℓ), x :=
        Finset.prod_le_prod' (fun x hx => (Finset.mem_Icc.1 hx).1)


 
theorem erdos_137_eventually_not_powerful_of_abc (h : AbcInequality) (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ¬ (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by
  have h935 := Erdos935All.erdos_935_parts_i_of_abc h (1 / 2) (by norm_num) (k - 1) (by omega)
  
  have hshift : ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc (n + 1) ((n + 1) + (k - 1)), m) : ℕ) : ℝ)
        < ((n + 1 : ℕ) : ℝ) ^ (2 + (1 / 2 : ℝ)) :=
    (tendsto_add_atTop_nat 1).eventually h935
  filter_upwards [hshift] with n hn hpow
  set m := n + 1 with hm
  set M := ∏ x ∈ Finset.Icc m (m + (k - 1)), x with hMdef
  rw [Ioc_eq_Icc n k (by omega)] at hpow
  have hm1 : 1 ≤ m := by omega
  have hM0 : M ≠ 0 := by
    rw [hMdef, Finset.prod_ne_zero_iff]
    intro x hx; have := (Finset.mem_Icc.1 hx).1; omega
  rw [B_two_eq_self_of_powerful hM0 hpow] at hn
  have hlow : m ^ 3 ≤ M := by
    calc m ^ 3 ≤ m ^ (k - 1 + 1) := Nat.pow_le_pow_right hm1 (by omega)
      _ ≤ M := pow_le_prod m (k - 1)
  have hlowR : (m : ℝ) ^ (3 : ℝ) ≤ (M : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hlow
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hexp : (m : ℝ) ^ (2 + (1 / 2 : ℝ)) ≤ (m : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm1R (by norm_num)
  linarith

 
theorem erdos_137_finite_of_abc (h : AbcInequality) (k : ℕ) (hk : 3 ≤ k) :
    {n : ℕ | (∏ x ∈ Finset.Ioc n (n + k), x).Powerful}.Finite := by
  have := erdos_137_eventually_not_powerful_of_abc h k hk
  rw [Filter.eventually_atTop] at this
  obtain ⟨N, hN⟩ := this
  refine (Set.finite_lt_nat N).subset ?_
  intro n hn
  by_contra hlt
  exact hN n (by simpa using hlt) hn

end Erdos137Abc
