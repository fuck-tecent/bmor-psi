import Conjectures.EmberEdisonNumberTheory.OeisErdos935ConsecutivePowerfulParts.Erdos367Abc

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos935iii.lean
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

open Filter Real Topology

namespace Erdos935iii

open AbcStatement Erdos935Abc Erdos367Abc

 
lemma g_two_le (p x y : ℕ) (hp : 1 ≤ p) :
    g 2 p (x + y) ≤ g 2 p x * p ^ y * p ^ (min x y) := by
  unfold g
  have h1 : 1 ≤ p ^ (min x y) := Nat.one_le_pow _ _ hp
  by_cases hx : 2 ≤ x
  · rw [if_pos (by omega : 2 ≤ x + y), if_pos hx, pow_add]
    calc p ^ x * p ^ y = p ^ x * p ^ y * 1 := (mul_one _).symm
      _ ≤ p ^ x * p ^ y * p ^ (min x y) := Nat.mul_le_mul_left _ h1
  · rw [if_neg hx, one_mul, ← pow_add]
    by_cases hxy : 2 ≤ x + y
    · rw [if_pos hxy]
      exact Nat.pow_le_pow_right hp (by omega)
    · rw [if_neg hxy]
      exact Nat.one_le_pow _ _ hp

 
lemma prod_pow_of_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ (n.factorization p) = n := by
  rw [← Finsupp.prod_of_support_subset n.factorization (by rwa [Nat.support_factorization])
    (fun p k => p ^ k) (fun _ _ => pow_zero _)]
  exact Nat.prod_factorization_pow_eq_self hn

 
lemma gcd_mul_dvd (x y c : ℕ) : Nat.gcd (x * y) c ∣ Nat.gcd x c * Nat.gcd y c := by
  have hd : Nat.gcd (x * y) c ∣ Nat.gcd (Nat.gcd (x * y) c) x * Nat.gcd (Nat.gcd (x * y) c) y :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_left _ _)
  refine hd.trans (mul_dvd_mul ?_ ?_)
  · rw [Nat.gcd_comm x c]
    exact Nat.gcd_dvd_gcd_of_dvd_left x (Nat.gcd_dvd_right _ _)
  · rw [Nat.gcd_comm y c]
    exact Nat.gcd_dvd_gcd_of_dvd_left y (Nat.gcd_dvd_right _ _)

 
lemma B2_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Erdos367.B 2 (a * b) ≤ Erdos367.B 2 a * b * Nat.gcd a b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  set S := (a * b).primeFactors with hS
  have hSa : a.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right a b) hab
  have hSb : b.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left b a) hab
  have hg0 : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  have hSg : (Nat.gcd a b).primeFactors ⊆ S :=
    Nat.primeFactors_mono ((Nat.gcd_dvd_left a b).trans (dvd_mul_right a b)) hab
  have hbS : b = ∏ p ∈ S, p ^ (b.factorization p) := (prod_pow_of_subset hb hSb).symm
  have hgS : Nat.gcd a b = ∏ p ∈ S, p ^ (min (a.factorization p) (b.factorization p)) := by
    rw [← prod_pow_of_subset hg0 hSg]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.factorization_gcd ha hb, Finsupp.inf_apply]
  have hR : Erdos367.B 2 a * b * Nat.gcd a b = ∏ p ∈ S,
      (g 2 p (a.factorization p) * p ^ (b.factorization p) *
        p ^ (min (a.factorization p) (b.factorization p))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← B_eq_prod_of_subset 2 a hSa,
      ← hbS, ← hgS]
  rw [hR, B_eq_prod 2 (a * b), Nat.factorization_mul ha hb]
  apply Finset.prod_le_prod'
  intro p hp
  simpa using g_two_le p (a.factorization p) (b.factorization p)
    (Nat.prime_of_mem_primeFactors hp).one_lt.le

 
lemma gcd_prod_dvd (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) :
    Nat.gcd (∏ i ∈ s, f i) c ∣ ∏ i ∈ s, Nat.gcd (f i) c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (gcd_mul_dvd (f a) _ c).trans (mul_dvd_mul_left _ ih)

 
lemma gcd_consecutive_le (n ℓ : ℕ) :
    Nat.gcd (∏ m ∈ Finset.Icc n (n + ℓ), m) (n + ℓ + 1) ≤ (ℓ + 1) ^ (ℓ + 1) := by
  have hpos : 0 < ∏ i ∈ Finset.Icc n (n + ℓ), Nat.gcd i (n + ℓ + 1) := by
    apply Finset.prod_pos
    intro i _
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  calc Nat.gcd (∏ m ∈ Finset.Icc n (n + ℓ), m) (n + ℓ + 1)
      ≤ ∏ i ∈ Finset.Icc n (n + ℓ), Nat.gcd i (n + ℓ + 1) :=
        Nat.le_of_dvd hpos (gcd_prod_dvd _ _ _)
    _ ≤ (ℓ + 1) ^ (Finset.Icc n (n + ℓ)).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hd : Nat.gcd i (n + ℓ + 1) ∣ (n + ℓ + 1) - i :=
          Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have := Nat.le_of_dvd (by omega) hd
        omega
    _ = (ℓ + 1) ^ (ℓ + 1) := by
        rw [Nat.card_Icc]
        congr 1
        omega

 
lemma B_succ_le (n ℓ : ℕ) (hn : 1 ≤ n) :
    Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (ℓ + 1)), m) ≤
      Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) * (n + ℓ + 1) * (ℓ + 1) ^ (ℓ + 1) := by
  have hP : ∏ m ∈ Finset.Icc n (n + ℓ), m ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    rw [Finset.mem_Icc] at hm
    omega
  have hsplit : ∏ m ∈ Finset.Icc n (n + (ℓ + 1)), m =
      (∏ m ∈ Finset.Icc n (n + ℓ), m) * (n + ℓ + 1) := by
    rw [show n + (ℓ + 1) = n + ℓ + 1 by ring, Finset.prod_Icc_succ_top (by omega)]
  rw [hsplit]
  calc Erdos367.B 2 ((∏ m ∈ Finset.Icc n (n + ℓ), m) * (n + ℓ + 1))
      ≤ Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) * (n + ℓ + 1) *
          Nat.gcd (∏ m ∈ Finset.Icc n (n + ℓ), m) (n + ℓ + 1) :=
        B2_mul_le hP (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (gcd_consecutive_le n ℓ)

 
lemma base_case (h : AbcInequality) :
    Tendsto (fun n : ℕ ↦
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ (2 + 1))
      atTop (nhds 0) := by
  have hev := erdos_935_parts_i_of_abc_le_two h (1 / 2) (by norm_num) 2 (by norm_num) le_rfl
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n
    positivity
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    calc ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (2 + 1 / 2 : ℝ) := hn.le
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (2 + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
          norm_num

 
lemma step (ℓ : ℕ)
    (ih : Tendsto (fun n : ℕ ↦
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (ℓ + 1)), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1 + 1))
      atTop (nhds 0) := by
  set C : ℝ := ((ℓ : ℝ) + 1) ^ (ℓ + 1) with hC
  have h1 : Tendsto (fun n : ℕ ↦ 1 + ((ℓ : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have := tendsto_const_div_atTop_nhds_zero_nat ((ℓ : ℝ) + 1)
    simpa using tendsto_const_nhds.add this
  have hlim : Tendsto (fun n : ℕ ↦
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1) * C *
        (1 + ((ℓ : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) := by
    simpa using (ih.mul_const C).mul h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have key := B_succ_le n ℓ hn
    have keyR : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (ℓ + 1)), m) : ℕ) : ℝ) ≤
        ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) * ((n : ℝ) + ℓ + 1) * C := by
      have := (Nat.cast_le (α := ℝ)).mpr key
      push_cast at this
      simpa [hC] using this
    rw [div_le_iff₀ (by positivity)]
    calc ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (ℓ + 1)), m) : ℕ) : ℝ)
        ≤ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) * ((n : ℝ) + ℓ + 1) * C :=
          keyR
      _ = ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1) * C *
            (1 + ((ℓ : ℝ) + 1) / (n : ℝ)) * (n : ℝ) ^ (ℓ + 1 + 1) := by
          field_simp
          ring


 
theorem erdos_935_parts_iii_of_abc (h : AbcInequality) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact base_case h
  | succ ℓ _ ih => exact step ℓ ih

end Erdos935iii
