import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/NonWieferich.lean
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

structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1





 
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

 

namespace NonWieferichFromAlpoge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

 
lemma rad_le_of_primes_dvd {m M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ M) : naturalRadical m ≤ M := by
  have hsub : m.primeFactors ⊆ M.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hM.ne'⟩
  unfold naturalRadical
  exact Nat.le_of_dvd hM
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))



 
lemma abc_gcd {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hab : NaturalInequalityAt ε K)
    {A B C P : ℕ} (hA : 0 < A) (hB : 0 < B) (hsum : A + B = C) (hP : 0 < P)
    (hPdiv : ∀ p, p.Prime → p ∣ A * C → p ∣ P) :
    (C : ℝ) ≤ K * ((P : ℝ) * B) ^ (1 + ε) := by
  have hC : 0 < C := by omega
  set g := Nat.gcd A C with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A C
  have hgC : g ∣ C := Nat.gcd_dvd_right A C
  have hgB : g ∣ B := by
    have : B = C - A := by omega
    rw [this]; exact Nat.dvd_sub hgC hgA
  obtain ⟨a, ha⟩ := hgA
  obtain ⟨b, hb⟩ := hgB
  obtain ⟨c, hc⟩ := hgC
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have habc : a + b = c := by
    have : g * (a + b) = g * c := by rw [mul_add, ← ha, ← hb, ← hc, hsum]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hcop : Nat.Coprime a c := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := C) (by rw [← hg]; exact hg0)
    rw [← hg, ha, hc, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
    exact this
  have hcopab : Nat.Coprime a b := by
    rw [← habc] at hcop
    exact Nat.coprime_add_self_right.mp (by rwa [add_comm] at hcop)
  have key := hab a b c ha0 hb0 hcopab habc
  have hc0 : 0 < c := by omega
  
  have hrad : naturalRadical (a * b * c) ≤ P * b := by
    apply rad_le_of_primes_dvd (Nat.mul_pos hP hb0)
    intro p hp hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_right (ha ▸ Dvd.dvd.mul_left h2 g) C)) b
      · exact Dvd.dvd.mul_left h2 P
    · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_left (hc ▸ Dvd.dvd.mul_left h1 g) A)) b
  have hradR : (naturalRadical (a * b * c) : ℝ) ≤ (P : ℝ) * b := by exact_mod_cast hrad
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have h1 : (c : ℝ) ≤ K * ((P : ℝ) * b) ^ (1 + ε) :=
    key.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR (by linarith)) hK)
  have hCR : (C : ℝ) = g * c := by rw [hc]; push_cast; ring
  have hBR : (B : ℝ) = g * b := by rw [hb]; push_cast; ring
  rw [hCR, hBR]
  have hpos : (0 : ℝ) ≤ (P : ℝ) * b := by positivity
  calc (g : ℝ) * c ≤ g * (K * ((P : ℝ) * b) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * ((g : ℝ) * ((P : ℝ) * b) ^ (1 + ε)) := by ring
    _ ≤ K * ((g : ℝ) ^ (1 + ε) * ((P : ℝ) * b) ^ (1 + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos _)
        calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hgR (by linarith)
    _ = K * ((P : ℝ) * (g * b)) ^ (1 + ε) := by
        rw [← Real.mul_rpow (by positivity) hpos]; ring_nf

lemma tower_pos (m : ℕ) : 0 < tower 3 m := by
  show 0 < 2 ^ tower 2 m
  positivity


 
lemma binom_cong (p t : ℤ) (k : ℕ) : p ^ 2 ∣ (1 + p * t) ^ k - 1 - k * p * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * (1 + p * t) + k * t ^ 2, ?_⟩
    have e : (1 + p * t) ^ k = 1 + k * p * t + p ^ 2 * u := by linarith [hu]
    rw [pow_succ, e]
    push_cast
    ring

 
lemma not_wieferich_of_exact {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 ^ n - 1)
    (hndvd : ¬ p ^ 2 ∣ 2 ^ n - 1) : ¬ IsWieferichPrime p := by
  intro hw
  have hw' := hw.sq_dvd_pow_sub_one
  have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : (1 : ℕ) ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hdvdZ : (p : ℤ) ∣ 2 ^ n - 1 := by
    have := Int.natCast_dvd_natCast.mpr hdvd
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hndvdZ : ¬ (p : ℤ) ^ 2 ∣ 2 ^ n - 1 := by
    intro hc
    apply hndvd
    have : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]
      exact hc
    exact Int.natCast_dvd_natCast.mp this
  have hwZ : (p : ℤ) ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    have := Int.natCast_dvd_natCast.mpr hw'
    push_cast [Nat.cast_sub h2] at this
    exact this
  obtain ⟨t, ht⟩ := hdvdZ
  have h2n : (2 : ℤ) ^ n = 1 + p * t := by linarith
  have hA : (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1)) ^ n - 1 := by
    have := sub_dvd_pow_sub_pow ((2 : ℤ) ^ (p - 1)) 1 n
    rw [one_pow] at this
    exact dvd_trans hwZ this
  have hB : ((2 : ℤ) ^ (p - 1)) ^ n = (1 + p * t) ^ (p - 1) := by
    rw [← pow_mul, mul_comm, pow_mul, h2n]
  rw [hB] at hA
  have hC := binom_cong (p : ℤ) t (p - 1)
  have hD : (p : ℤ) ^ 2 ∣ ((p - 1 : ℕ) : ℤ) * p * t := by
    have := dvd_sub hA hC
    have e : (1 + (p : ℤ) * t) ^ (p - 1) - 1 - ((1 + (p : ℤ) * t) ^ (p - 1) - 1 -
        ((p - 1 : ℕ) : ℤ) * p * t) = ((p - 1 : ℕ) : ℤ) * p * t := by ring
    rwa [e] at this
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hE : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * t := by
    have : (p : ℤ) * p ∣ (p : ℤ) * (((p - 1 : ℕ) : ℤ) * t) := by
      have e : (p : ℤ) * (((p - 1 : ℕ) : ℤ) * t) = ((p - 1 : ℕ) : ℤ) * p * t := by ring
      rw [e, ← sq]
      exact hD
    exact (mul_dvd_mul_iff_left hp0).mp this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hE with h3 | h3
  · have e : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      push_cast [Nat.cast_sub hp.one_lt.le]
      ring
    rw [e] at h3
    have h4 : (p : ℤ) ∣ (p : ℤ) - ((p : ℤ) - 1) := dvd_sub (dvd_refl (p : ℤ)) h3
    rw [show (p : ℤ) - ((p : ℤ) - 1) = 1 by ring] at h4
    exact hpZ.not_dvd_one h4
  · apply hndvdZ
    obtain ⟨s, hs⟩ := h3
    exact ⟨s, by rw [ht, hs]; ring⟩

 
def exactPart (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with m.factorization p = 1, p

 
lemma rad_sq_le (m : ℕ) (hm : m ≠ 0) : naturalRadical m ^ 2 ≤ exactPart m * m := by
  have hmprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    have := Nat.prod_factorization_pow_eq_self hm
    rwa [Nat.prod_factorization_eq_prod_primeFactors] at this
  unfold naturalRadical exactPart
  rw [Finset.prod_filter]
  calc (∏ p ∈ m.primeFactors, p) ^ 2 = ∏ p ∈ m.primeFactors, p ^ 2 :=
        (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ m.primeFactors, ((if m.factorization p = 1 then p else 1) * p ^ m.factorization p) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hv : 1 ≤ m.factorization p :=
          (hpp.dvd_iff_one_le_factorization hm).mp (Nat.dvd_of_mem_primeFactors hp)
        by_cases h1 : m.factorization p = 1
        · rw [if_pos h1, h1]; ring_nf; exact le_rfl
        · rw [if_neg h1, one_mul]
          exact Nat.pow_le_pow_right hpp.pos (by omega)
    _ = (∏ p ∈ m.primeFactors, if m.factorization p = 1 then p else 1) *
          ∏ p ∈ m.primeFactors, p ^ m.factorization p := Finset.prod_mul_distrib
    _ = (∏ p ∈ m.primeFactors, if m.factorization p = 1 then p else 1) * m := by rw [hmprod]

 
lemma wief_real {K R S X : ℝ} (hK : 1 ≤ K) (hR : 0 ≤ R) (hX : 0 < X)
    (h1 : X ≤ K * (2 * R) ^ ((3 : ℝ) / 2)) (h2 : R ^ 2 ≤ S * X) : X ≤ 64 * K ^ 4 * S ^ 3 := by
  have hZ : 0 ≤ 2 * R := by positivity
  have e : ((2 * R) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (2 * R) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ, ← Real.rpow_natCast]
    norm_num
  have h3 : X ^ 2 ≤ K ^ 2 * (2 * R) ^ 3 := by
    have := pow_le_pow_left₀ hX.le h1 2
    rwa [mul_pow, e] at this
  have h4 : X ^ 4 ≤ K ^ 4 * (2 * R) ^ 6 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    calc X ^ 4 = (X ^ 2) ^ 2 := by ring
      _ ≤ (K ^ 2 * (2 * R) ^ 3) ^ 2 := this
      _ = K ^ 4 * (2 * R) ^ 6 := by ring
  have h5 : R ^ 6 ≤ S ^ 3 * X ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) h2 3
    calc R ^ 6 = (R ^ 2) ^ 3 := by ring
      _ ≤ (S * X) ^ 3 := this
      _ = S ^ 3 * X ^ 3 := by ring
  have h6 : X * X ^ 3 ≤ (64 * K ^ 4 * S ^ 3) * X ^ 3 := by
    calc X * X ^ 3 = X ^ 4 := by ring
      _ ≤ K ^ 4 * (2 * R) ^ 6 := h4
      _ = 64 * K ^ 4 * R ^ 6 := by ring
      _ ≤ 64 * K ^ 4 * (S ^ 3 * X ^ 3) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (64 * K ^ 4 * S ^ 3) * X ^ 3 := by ring
  exact le_of_mul_le_mul_right h6 (pow_pos hX 3)

 
lemma two_pow_le {K : ℝ} (hab : NaturalInequalityAt (1 / 2) K) (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ n ≤ 64 * K ^ 4 * (exactPart (2 ^ n - 1) : ℝ) ^ 3 := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  set m := 2 ^ n - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hsum : 1 + m = 2 ^ n := by omega
  have key := hab 1 m (2 ^ n) one_pos hm1 (Nat.coprime_one_left m) hsum
  have hrad0 : 0 < naturalRadical m :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hrad : naturalRadical (1 * m * 2 ^ n) ≤ 2 * naturalRadical m := by
    apply rad_le_of_primes_dvd (Nat.mul_pos two_pos hrad0)
    intro p hp hdvd
    rw [one_mul] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h1, by omega⟩)) 2
    · exact Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h1) _
  have hsq := rad_sq_le m (by omega)
  have hX : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (2 : ℝ) ^ n ≤ K * (2 * (naturalRadical m : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hr : (naturalRadical (1 * m * 2 ^ n) : ℝ) ≤ 2 * (naturalRadical m : ℝ) := by
      exact_mod_cast hrad
    have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [e] at key
    push_cast at key
    exact key.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by norm_num)) (by linarith))
  have h2 : (naturalRadical m : ℝ) ^ 2 ≤ (exactPart m : ℝ) * 2 ^ n := by
    have hle : exactPart m * m ≤ exactPart m * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast hsq.trans hle
  exact wief_real hK (Nat.cast_nonneg _) hX h1 h2


 
theorem infinite_not_wieferich_of_weak (h : AbcInequalityRationals.WeakStatement) :
    {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  intro hfin
  obtain ⟨T, hTpos, hab0⟩ := h 1
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hab0
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast hTpos
  clear hKdef
  have hab : NaturalInequalityAt (1 / 2) K := by
    rw [show (1 : ℝ) / ((1 : ℕ) + 1) = 1 / 2 by norm_num] at hab0
    exact hab0
  clear hab0
  set P : ℕ := ∏ p ∈ hfin.toFinset, p with hP
  have hP0 : 0 < P := Finset.prod_pos (fun p hp => (hfin.mem_toFinset.mp hp).1.pos)
  have hS : ∀ n, 1 ≤ n → exactPart (2 ^ n - 1) ≤ P := by
    intro n hn
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hm0 : 2 ^ n - 1 ≠ 0 := by omega
    apply Nat.le_of_dvd hP0
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpf, hv⟩ := hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    rw [hfin.mem_toFinset]
    refine ⟨hpp, not_wieferich_of_exact hpp (Nat.dvd_of_mem_primeFactors hpf) ?_⟩
    intro hsq
    have := (hpp.pow_dvd_iff_le_factorization hm0).mp hsq
    omega
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (64 * K ^ 4 * (P : ℝ) ^ 3) (by norm_num : (1 : ℝ) < 2)
  have hC1 : (1 : ℝ) ≤ 64 * K ^ 4 * (P : ℝ) ^ 3 := by
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP0
    have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
    have hP3 : 1 ≤ (P : ℝ) ^ 3 := one_le_pow₀ hP1
    nlinarith
  have hn1 : 1 ≤ n := by
    by_contra h0
    push Not at h0
    have : n = 0 := by omega
    rw [this, pow_zero] at hn
    linarith
  have hb := two_pow_le hab hK1 n hn1
  have hSP : (exactPart (2 ^ n - 1) : ℝ) ≤ P := by exact_mod_cast hS n hn1
  have hS3 : (exactPart (2 ^ n - 1) : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hSP 3
  have hK4 : (0 : ℝ) ≤ 64 * K ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hS3 hK4
  linarith

end NonWieferichFromAlpoge
