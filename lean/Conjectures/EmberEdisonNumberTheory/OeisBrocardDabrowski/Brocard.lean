import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Brocard.lean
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

namespace BrocardFromAlpoge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement
open Nat

 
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



 
lemma brocard_real {K A Y F pr : ℝ} {x : ℕ} (hK : 1 ≤ K) (hA : 1 ≤ A) (hY : 1 ≤ Y)
    (hpr0 : 0 ≤ pr) (hpr : pr ≤ 4 ^ x) (hF : F < Y ^ 2)
    (habc : Y ^ 2 ≤ K * (pr * Y * A) ^ ((3 : ℝ) / 2)) :
    F < K ^ 4 * A ^ 6 * 4096 ^ x := by
  have hY0 : 0 < Y := by linarith
  have hA0 : 0 < A := by linarith
  have hK0 : 0 < K := by linarith
  have h4 : (0 : ℝ) < 4 ^ x := by positivity
  set Z : ℝ := 4 ^ x * Y * A with hZ
  have hZ0 : 0 < Z := by positivity
  have hle : pr * Y * A ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpr hY0.le) hA0.le
  have h1 : Y ^ 2 ≤ K * Z ^ ((3 : ℝ) / 2) :=
    habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (by norm_num)) hK0.le)
  have h2 : (Y ^ 2) ^ 2 ≤ (K * Z ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (Z ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = Z ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le, ← Real.rpow_natCast]
    norm_num
  have h43 : ((4 : ℝ) ^ x) ^ 3 = 64 ^ x := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : Y * Y ^ 3 ≤ (K ^ 2 * 64 ^ x * A ^ 3) * Y ^ 3 := by
    have e : (K * Z ^ ((3 : ℝ) / 2)) ^ 2 = K ^ 2 * Z ^ 3 := by rw [mul_pow, h3]
    rw [e, hZ] at h2
    have e2 : (4 ^ x * Y * A) ^ 3 = ((4 : ℝ) ^ x) ^ 3 * Y ^ 3 * A ^ 3 := by ring
    rw [e2, h43] at h2
    nlinarith [h2]
  have h6 : Y ≤ K ^ 2 * 64 ^ x * A ^ 3 := le_of_mul_le_mul_right h5 (pow_pos hY0 3)
  have h7 : Y ^ 2 ≤ (K ^ 2 * 64 ^ x * A ^ 3) ^ 2 := pow_le_pow_left₀ hY0.le h6 2
  have h64 : ((64 : ℝ) ^ x) ^ 2 = 4096 ^ x := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e3 : (K ^ 2 * 64 ^ x * A ^ 3) ^ 2 = K ^ 4 * A ^ 6 * ((64 : ℝ) ^ x) ^ 2 := by ring
  rw [e3, h64] at h7
  linarith


 
theorem brocard_dabrowski_of_weak (h : AbcInequalityRationals.WeakStatement) (A : ℕ) (hA : 0 < A) :
    {p : ℕ × ℕ | p.1 ! + A = p.2 ^ 2}.Finite := by
  obtain ⟨T, hTpos, hab0⟩ := h 1
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hab0
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast hTpos
  clear hKdef
  have hab : NaturalInequalityAt (1 / 2) K := by
    rw [show (1 : ℝ) / ((1 : ℕ) + 1) = 1 / 2 by norm_num] at hab0
    exact hab0
  clear hab0
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (FloorSemiring.eventually_mul_pow_lt_factorial_sub (K ^ 4 * (A : ℝ) ^ 6) (4096 : ℝ) 0)
  refine ((Set.finite_Iic N).prod (Set.finite_Iic (N ! + A))).subset ?_
  rintro ⟨x, y⟩ hxy
  simp only [Set.mem_ofPred_eq] at hxy
  have hy1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0] at hxy
      have := Nat.factorial_pos x
      simp at hxy
      omega
    · exact h0
  have hmain := abc_gcd (by norm_num) (by linarith) hab (A := x !) (B := A) (C := y ^ 2)
    (P := primorial x * y) (Nat.factorial_pos x) hA hxy (Nat.mul_pos (primorial_pos x) hy1) (by
      intro p hp hdvd
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
      · exact Dvd.dvd.mul_right ((hp.dvd_primorial_iff).2 ((hp.dvd_factorial).1 h1)) y
      · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h1) _)
  push_cast at hmain
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hmain
  have hlt : ((x ! : ℕ) : ℝ) < K ^ 4 * (A : ℝ) ^ 6 * 4096 ^ x :=
    brocard_real (pr := (primorial x : ℝ)) hK1 hAR (by exact_mod_cast hy1) (Nat.cast_nonneg _)
      (by exact_mod_cast primorial_le_four_pow x)
      (by exact_mod_cast (show x ! < y ^ 2 by omega)) hmain
  have hxN : x < N := by
    by_contra hge
    push Not at hge
    have := hN x hge
    simp only [Nat.sub_zero] at this
    linarith
  have hyle : y ≤ N ! + A := by
    have h1 : x ! ≤ N ! := Nat.factorial_le hxN.le
    have h2 : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
    omega
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hxN.le, hyle⟩



 
theorem brocard_finite_of_weak (h : AbcInequalityRationals.WeakStatement) :
    {n | ∃ m, n ! + 1 = m ^ 2}.Finite := by
  refine ((brocard_dabrowski_of_weak h 1 one_pos).image Prod.fst).subset ?_
  rintro n ⟨m, hm⟩
  exact ⟨(n, m), hm, rfl⟩

end BrocardFromAlpoge
