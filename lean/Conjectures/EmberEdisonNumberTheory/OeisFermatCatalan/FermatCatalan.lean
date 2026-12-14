import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/FermatCatalan.lean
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

open scoped Function

namespace FermatCatalanConjecture





 
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

 
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

end FermatCatalanConjecture

 

namespace FermatCatalanFromAlpoge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

 
lemma pair_bound {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : (1 / n : ℝ) + 1 / k < 1) :
    (1 / n : ℝ) + 1 / k ≤ 5 / 6 := by
  have pn : (0 : ℝ) < 1 / n := one_div_pos.mpr (by exact_mod_cast hn)
  have pk : (0 : ℝ) < 1 / k := one_div_pos.mpr (by exact_mod_cast hk)
  have hn2 : 2 ≤ n := by
    by_contra hc
    have h1 : n = 1 := by omega
    subst h1
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hk2 : 2 ≤ k := by
    by_contra hc
    have h1 : k = 1 := by omega
    subst h1
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hn' : (1 / n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hk' : (1 / k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
  rcases (show 6 ≤ n ∨ 6 ≤ k ∨ (n < 6 ∧ k < 6) by omega) with h6 | h6 | ⟨hn6, hk6⟩
  · have : (1 / n : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h6)
    linarith
  · have : (1 / k : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h6)
    linarith
  · interval_cases n <;> interval_cases k <;> (try norm_num at h) <;> norm_num

 
lemma triple_bound {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / m : ℝ) + 1 / n + 1 / k < 1) : (1 / m : ℝ) + 1 / n + 1 / k ≤ 41 / 42 := by
  have pm : (0 : ℝ) < 1 / m := one_div_pos.mpr (by exact_mod_cast hm)
  have pn : (0 : ℝ) < 1 / n := one_div_pos.mpr (by exact_mod_cast hn)
  have pk : (0 : ℝ) < 1 / k := one_div_pos.mpr (by exact_mod_cast hk)
  rcases (show 7 ≤ m ∨ 7 ≤ n ∨ 7 ≤ k ∨ (m < 7 ∧ n < 7 ∧ k < 7) by omega) with
    h7 | h7 | h7 | ⟨hm7, hn7, hk7⟩
  · have h1 : (1 / m : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
    have h2 := pair_bound hn hk (by linarith)
    linarith
  · have h1 : (1 / n : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
    have h2 := pair_bound hm hk (by linarith)
    linarith
  · have h1 : (1 / k : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
    have h2 := pair_bound hm hn (by linarith)
    linarith
  · interval_cases m <;> interval_cases n <;> interval_cases k <;> (try norm_num at h) <;> norm_num

 
lemma root_le {x e : ℕ} {Y : ℝ} (he : 0 < e) (hx : ((x ^ e : ℕ) : ℝ) ≤ Y) :
    (x : ℝ) ≤ Y ^ (1 / (e : ℝ)) := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  push_cast at hx
  have h1 : ((x : ℝ) ^ e) ^ (1 / (e : ℝ)) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0,
      mul_one_div_cancel (by exact_mod_cast he.ne'), Real.rpow_one]
  calc (x : ℝ) = ((x : ℝ) ^ e) ^ (1 / (e : ℝ)) := h1.symm
    _ ≤ Y ^ (1 / (e : ℝ)) := Real.rpow_le_rpow (by positivity) hx (by positivity)

 
lemma real_core {K Y x y z r e1 e2 e3 : ℝ}
    (hY1 : 1 ≤ Y) (hK : 0 ≤ K) (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hxY : x ≤ Y ^ e1) (hyY : y ≤ Y ^ e2) (hzY : z ≤ Y ^ e3)
    (hsum : e1 + e2 + e3 ≤ 41 / 42) (hrad : r ≤ x * y * z)
    (habc : Y ≤ K * r ^ ((43 : ℝ) / 42)) : Y ≤ K ^ (1764 : ℕ) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have n1 : 0 ≤ Y ^ e1 := Real.rpow_nonneg hY0.le _
  have n2 : 0 ≤ Y ^ e2 := Real.rpow_nonneg hY0.le _
  have hxyz : x * y * z ≤ Y ^ ((41 : ℝ) / 42) := by
    calc x * y * z ≤ Y ^ e1 * Y ^ e2 * Y ^ e3 :=
          mul_le_mul (mul_le_mul hxY hyY hy n1) hzY hz (mul_nonneg n1 n2)
      _ = Y ^ (e1 + e2 + e3) := by rw [Real.rpow_add hY0, Real.rpow_add hY0]
      _ ≤ Y ^ ((41 : ℝ) / 42) := Real.rpow_le_rpow_of_exponent_le hY1 hsum
  have hr' : r ^ ((43 : ℝ) / 42) ≤ Y ^ ((1763 : ℝ) / 1764) := by
    calc r ^ ((43 : ℝ) / 42) ≤ (Y ^ ((41 : ℝ) / 42)) ^ ((43 : ℝ) / 42) :=
          Real.rpow_le_rpow hr (hrad.trans hxyz) (by norm_num)
      _ = Y ^ ((1763 : ℝ) / 1764) := by rw [← Real.rpow_mul hY0.le]; norm_num
  have h1 : Y ≤ K * Y ^ ((1763 : ℝ) / 1764) :=
    habc.trans (mul_le_mul_of_nonneg_left hr' hK)
  have hsplit : Y = Y ^ ((1763 : ℝ) / 1764) * Y ^ ((1 : ℝ) / 1764) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hpos : 0 < Y ^ ((1763 : ℝ) / 1764) := Real.rpow_pos_of_pos hY0 _
  have h2 : Y ^ ((1 : ℝ) / 1764) ≤ K := by
    have h3 : Y ^ ((1763 : ℝ) / 1764) * Y ^ ((1 : ℝ) / 1764) ≤ Y ^ ((1763 : ℝ) / 1764) * K :=
      calc Y ^ ((1763 : ℝ) / 1764) * Y ^ ((1 : ℝ) / 1764) = Y := hsplit.symm
        _ ≤ K * Y ^ ((1763 : ℝ) / 1764) := h1
        _ = Y ^ ((1763 : ℝ) / 1764) * K := mul_comm _ _
    exact le_of_mul_le_mul_left h3 hpos
  have h3 : (Y ^ ((1 : ℝ) / 1764)) ^ (1764 : ℕ) ≤ K ^ (1764 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) h2 _
  have h4 : (Y ^ ((1 : ℝ) / 1764)) ^ (1764 : ℕ) = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  rw [h4] at h3
  exact h3

 
lemma radical_le {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    naturalRadical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hsub : (a ^ m * b ^ n * c ^ k).primeFactors ⊆ (a * b * c).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hp, hdvd, -⟩ := hp
    refine ⟨hp, ?_, habc.ne'⟩
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h2) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h2) _) _
    · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h1) _
  unfold naturalRadical
  exact Nat.le_of_dvd habc
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))


 
lemma core {K : ℝ} (hK : 0 ≤ K) (hab : NaturalInequalityAt (1 / ((41 : ℕ) + 1)) K)
    {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hcop : Nat.Coprime a b)
    (hsum : a ^ m + b ^ n = c ^ k) (hrec : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    ((c ^ k : ℕ) : ℝ) ≤ K ^ (1764 : ℕ) := by
  have hA : 0 < a ^ m := pow_pos ha m
  have hB : 0 < b ^ n := pow_pos hb n
  have h := hab (a ^ m) (b ^ n) (c ^ k) hA hB (Nat.Coprime.pow m n hcop) hsum
  have he : (1 : ℝ) + 1 / (((41 : ℕ) : ℝ) + 1) = 43 / 42 := by norm_num
  rw [he] at h
  have hrad : (naturalRadical (a ^ m * b ^ n * c ^ k) : ℝ) ≤ (a : ℝ) * b * c := by
    exact_mod_cast radical_le ha hb hc
  have hAC : ((a ^ m : ℕ) : ℝ) ≤ ((c ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_right _ _).trans_eq hsum
  have hBC : ((b ^ n : ℕ) : ℝ) ≤ ((c ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_left _ _).trans_eq hsum
  have hCC : ((c ^ k : ℕ) : ℝ) ≤ ((c ^ k : ℕ) : ℝ) := le_rfl
  have hY1 : (1 : ℝ) ≤ ((c ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_pos hc k).ne'
  exact real_core hY1 hK (Nat.cast_nonneg b) (Nat.cast_nonneg c) (Nat.cast_nonneg _)
    (root_le hm hAC) (root_le hn hBC) (root_le hk hCC) (triple_bound hm hn hk hrec) hrad h

lemma sum_Icc_eq (g : Fin 6 → ℝ) : ∑ i ∈ Finset.Icc (3 : Fin 6) 5, g i = g 3 + g 4 + g 5 := by
  rw [show Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} by decide]
  simp [Finset.sum_insert, add_assoc]


 
theorem fermat_catalan_of_weak (h : AbcInequalityRationals.WeakStatement) :
    FermatCatalanConjecture.fermatCatalanConjecture := by
  unfold FermatCatalanConjecture.fermatCatalanConjecture FermatCatalanConjecture.FermatCatalanSet
  obtain ⟨T, hTpos, hab⟩ := h 41
  have hK : (0 : ℝ) ≤ ((T : ℕ) : ℝ) := Nat.cast_nonneg _
  refine (Set.Finite.prod (Set.finite_Iic ((T) ^ 1764))
    (Set.Finite.prod (Set.finite_Iic ((T) ^ 1764))
      (Set.finite_Iic ((T) ^ 1764)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨f, ⟨hpos, hcop, hsum, hrec⟩, hf⟩
  simp only [Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  have h01 : Nat.Coprime (f 0) (f 1) := hcop (by simp) (by simp) (by decide)
  rw [sum_Icc_eq (fun i => (1 / f i : ℝ))] at hrec
  have hC := core hK hab (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5) h01 hsum hrec
  have hC' : (f 2) ^ (f 5) ≤ (T) ^ 1764 := by exact_mod_cast hC
  have hA : (f 0) ^ (f 3) ≤ (f 2) ^ (f 5) := (Nat.le_add_right _ _).trans_eq hsum
  have hB : (f 1) ^ (f 4) ≤ (f 2) ^ (f 5) := (Nat.le_add_left _ _).trans_eq hsum
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hA.trans hC', hB.trans hC', hC'⟩





 
theorem fermat_catalan_effective (h : AbcInequalityRationals.Statement)
    {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hcop : Nat.Coprime a b)
    (hsum : a ^ m + b ^ n = c ^ k) (hrec : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    c ^ k ≤ (tower 3 (12 * 41 + 90)) ^ 1764 := by
  have hC := core (Nat.cast_nonneg _) (h 41) ha hb hc hm hn hk hcop hsum hrec
  exact_mod_cast hC

 
lemma coords_le {M : ℕ} {f : Fin 6 → ℕ} (hpos : ∀ i, 0 < f i)
    (h0 : 2 ≤ f 0) (h1 : 2 ≤ f 1) (h2 : 2 ≤ f 2)
    (hsum : f 0 ^ f 3 + f 1 ^ f 4 = f 2 ^ f 5) (hC : f 2 ^ f 5 ≤ M) : ∀ i, f i ≤ M := by
  have hA : f 0 ^ f 3 ≤ M := ((Nat.le_add_right _ _).trans_eq hsum).trans hC
  have hB : f 1 ^ f 4 ≤ M := ((Nat.le_add_left _ _).trans_eq hsum).trans hC
  have base : ∀ x e : ℕ, 2 ≤ x → 0 < e → x ^ e ≤ M → x ≤ M ∧ e ≤ M := by
    intro x e hx he hxe
    refine ⟨(Nat.le_self_pow he.ne' x).trans hxe, ?_⟩
    have : e < 2 ^ e := Nat.lt_two_pow_self
    exact (this.le.trans (Nat.pow_le_pow_left hx e)).trans hxe
  obtain ⟨a0, a3⟩ := base _ _ h0 (hpos 3) hA
  obtain ⟨a1, a4⟩ := base _ _ h1 (hpos 4) hB
  obtain ⟨a2, a5⟩ := base _ _ h2 (hpos 5) hC
  intro i
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]


 
theorem fermat_catalan_tuples_of_weak (h : AbcInequalityRationals.WeakStatement) :
    {f : Fin 6 → ℕ | f ∈ FermatCatalanConjecture.FermatCatalanSet' ∧
      2 ≤ f 0 ∧ 2 ≤ f 1 ∧ 2 ≤ f 2}.Finite := by
  obtain ⟨T, hTpos, hab⟩ := h 41
  have hK : (0 : ℝ) ≤ ((T : ℕ) : ℝ) := Nat.cast_nonneg _
  refine (Set.Finite.pi (t := fun _ : Fin 6 => Set.Iic ((T) ^ 1764))
    (fun _ => Set.finite_Iic _)).subset ?_
  rintro f ⟨⟨hpos, hcop, hsum, hrec⟩, h0, h1, h2⟩
  have h01 : Nat.Coprime (f 0) (f 1) := hcop (by simp) (by simp) (by decide)
  rw [sum_Icc_eq (fun i => (1 / f i : ℝ))] at hrec
  have hC := core hK hab (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5) h01 hsum hrec
  have hC' : (f 2) ^ (f 5) ≤ (T) ^ 1764 := by exact_mod_cast hC
  simp only [Set.mem_univ_pi, Set.mem_Iic]
  exact coords_le hpos h0 h1 h2 hsum hC'

end FermatCatalanFromAlpoge
