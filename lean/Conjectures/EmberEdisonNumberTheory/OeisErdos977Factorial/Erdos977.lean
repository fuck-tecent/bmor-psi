import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos977.lean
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

namespace Nat



 

def maxPrimeFacFC (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

 
lemma le_maxPrimeFacFC
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ maxPrimeFacFC n := by
  have hmem : p ∈ n.primeFactorsList := (mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [maxPrimeFacFC, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

end Nat

 

namespace Erdos977FromAlpoge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement
open Nat Filter

 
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



 
lemma factorial_lt (K : ℝ) (hK : 1 ≤ K) (hab : NaturalInequalityAt (1 / 2) K) (n : ℕ) :
    ((n ! : ℕ) : ℝ) < K ^ 2 * 64 ^ (n + Nat.maxPrimeFacFC (n ! + 1)) := by
  set P := Nat.maxPrimeFacFC (n ! + 1) with hP
  have hY : 0 < n ! + 1 := by positivity
  have key := hab 1 (n !) (n ! + 1) one_pos (Nat.factorial_pos n) (Nat.coprime_one_left _)
    (by ring)
  
  have hrad : naturalRadical (1 * n ! * (n ! + 1)) ≤ primorial (n + P) := by
    apply rad_le_of_primes_dvd (primorial_pos _)
    intro p hp hdvd
    rw [one_mul] at hdvd
    apply (hp.dvd_primorial_iff).2
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · exact ((hp.dvd_factorial).1 h1).trans (Nat.le_add_right n P)
    · exact (Nat.le_maxPrimeFacFC hY.ne' hp h1).trans (Nat.le_add_left P n)
  have hradR : (naturalRadical (1 * n ! * (n ! + 1)) : ℝ) ≤ 4 ^ (n + P) := by
    have := hrad.trans (primorial_le_four_pow (n + P))
    exact_mod_cast this
  set R : ℝ := (naturalRadical (1 * n ! * (n ! + 1)) : ℝ) with hR
  set Y : ℝ := ((n ! + 1 : ℕ) : ℝ) with hYdef
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hY1 : 1 ≤ Y := by rw [hYdef]; exact_mod_cast hY
  have hkey : Y ≤ K * R ^ ((3 : ℝ) / 2) := by
    have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [e] at key
    exact key
  
  have h2 : Y ^ 2 ≤ (K * R ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hkey 2
  have h3 : (R ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = R ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, ← Real.rpow_natCast]
    norm_num
  have hR3 : R ^ 3 ≤ ((4 : ℝ) ^ (n + P)) ^ 3 := pow_le_pow_left₀ hR0 hradR 3
  have h64 : ((4 : ℝ) ^ (n + P)) ^ 3 = 64 ^ (n + P) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hY2 : Y ^ 2 ≤ K ^ 2 * 64 ^ (n + P) := by
    have e : (K * R ^ ((3 : ℝ) / 2)) ^ 2 = K ^ 2 * R ^ 3 := by rw [mul_pow, h3]
    rw [e] at h2
    calc Y ^ 2 ≤ K ^ 2 * R ^ 3 := h2
      _ ≤ K ^ 2 * ((4 : ℝ) ^ (n + P)) ^ 3 :=
          mul_le_mul_of_nonneg_left hR3 (by positivity)
      _ = K ^ 2 * 64 ^ (n + P) := by rw [h64]
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  have hlt : ((n ! : ℕ) : ℝ) < Y := by rw [hYdef]; push_cast; linarith
  linarith


 
theorem erdos_977_factorial_of_weak (h : AbcInequalityRationals.WeakStatement) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFacFC (n.factorial + 1) : ℝ) / n) atTop atTop := by
  obtain ⟨T, hTpos, hab0⟩ := h 1
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hab0
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast hTpos
  clear hKdef
  have hab : NaturalInequalityAt (1 / 2) K := by
    rw [show (1 : ℝ) / ((1 : ℕ) + 1) = 1 / 2 by norm_num] at hab0
    exact hab0
  clear hab0
  rw [tendsto_atTop]
  intro b
  set C : ℕ := ⌈b⌉₊ with hC
  
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (FloorSemiring.eventually_mul_pow_lt_factorial_sub (K ^ 2) ((64 : ℝ) ^ (C + 1)) 0)
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfact := hN n (by omega)
  simp only [Nat.sub_zero] at hfact
  have hmain := factorial_lt K hK1 hab n
  set P := Nat.maxPrimeFacFC (n ! + 1) with hP
  
  have hPC : C * n < P := by
    by_contra hle
    push Not at hle
    have hexp : n + P ≤ (C + 1) * n := by nlinarith
    have hpow : (64 : ℝ) ^ (n + P) ≤ ((64 : ℝ) ^ (C + 1)) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have : ((n ! : ℕ) : ℝ) < K ^ 2 * ((64 : ℝ) ^ (C + 1)) ^ n :=
      hmain.trans_le (mul_le_mul_of_nonneg_left hpow (by positivity))
    linarith
  have hPCR : (C : ℝ) * n < P := by exact_mod_cast hPC
  have hbC : b ≤ C := Nat.le_ceil b
  have : (C : ℝ) < (P : ℝ) / n := by rw [lt_div_iff₀ hnR]; linarith
  show b ≤ (Nat.maxPrimeFacFC (n.factorial + 1) : ℝ) / n
  have hfac : n.factorial = n ! := rfl
  rw [hfac, ← hP]
  linarith

end Erdos977FromAlpoge
