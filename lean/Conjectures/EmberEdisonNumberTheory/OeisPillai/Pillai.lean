import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Pillai.lean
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

namespace PillaiFromAlpoge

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



 
lemma pillai_real {H K a b c x y : ℝ} {m n : ℕ} (hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
    (hmn : ¬ (m = 2 ∧ n = 2)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hK : 1 ≤ K) (hxH : x ^ n ≤ H) (hyH : y ^ m ≤ H)
    (habc : H ≤ K * (a * b * x * y * c) ^ ((13 : ℝ) / 12)) :
    H ≤ Real.exp ((72 / 7) * (Real.log K + (13 / 12) * Real.log (a * b * c))) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hK0 : 0 < K := by linarith
  have hH1 : 1 ≤ H := le_trans (one_le_pow₀ hx) hxH
  have hH0 : 0 < H := by linarith
  have lx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have ly0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have lH0 : 0 ≤ Real.log H := Real.log_nonneg hH1
  have lK0 : 0 ≤ Real.log K := Real.log_nonneg hK
  have lxn : (n : ℝ) * Real.log x ≤ Real.log H := by
    have := Real.log_le_log (pow_pos hx0 n) hxH
    rwa [Real.log_pow] at this
  have lym : (m : ℝ) * Real.log y ≤ Real.log H := by
    have := Real.log_le_log (pow_pos hy0 m) hyH
    rwa [Real.log_pow] at this
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  
  have hsum : Real.log x + Real.log y ≤ 5 / 6 * Real.log H := by
    rcases (show 3 ≤ n ∨ 3 ≤ m by omega) with h3 | h3
    · have h3R : (3 : ℝ) ≤ n := by exact_mod_cast h3
      have e1 : 3 * Real.log x ≤ Real.log H :=
        le_trans (mul_le_mul_of_nonneg_right h3R lx0) lxn
      have e2 : 2 * Real.log y ≤ Real.log H :=
        le_trans (mul_le_mul_of_nonneg_right hm2R ly0) lym
      linarith
    · have h3R : (3 : ℝ) ≤ m := by exact_mod_cast h3
      have e1 : 2 * Real.log x ≤ Real.log H :=
        le_trans (mul_le_mul_of_nonneg_right hn2R lx0) lxn
      have e2 : 3 * Real.log y ≤ Real.log H :=
        le_trans (mul_le_mul_of_nonneg_right h3R ly0) lym
      linarith
  
  have hP : 0 < a * b * x * y * c := by positivity
  have lH := Real.log_le_log hH0 habc
  rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hP _).ne', Real.log_rpow hP,
    Real.log_mul (by positivity) hc0.ne', Real.log_mul (by positivity) hy0.ne',
    Real.log_mul (by positivity) hx0.ne', Real.log_mul ha0.ne' hb0.ne'] at lH
  have labc : Real.log (a * b * c) = Real.log a + Real.log b + Real.log c := by
    rw [Real.log_mul (by positivity) hc0.ne', Real.log_mul ha0.ne' hb0.ne']
  have key : Real.log H ≤ (72 / 7) * (Real.log K + (13 / 12) * Real.log (a * b * c)) := by
    rw [labc]
    linarith
  calc H = Real.exp (Real.log H) := (Real.exp_log hH0).symm
    _ ≤ _ := Real.exp_le_exp.mpr key




 
theorem pillais_conjecture_of_weak (h : AbcInequalityRationals.WeakStatement)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
  obtain ⟨T, hTpos, hab0⟩ := h 11
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hab0
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast hTpos
  clear hKdef
  have hab : NaturalInequalityAt (1 / 12) K := by
    rw [show (1 : ℝ) / ((11 : ℕ) + 1) = 1 / 12 by norm_num] at hab0
    exact hab0
  clear hab0
  
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp ((72 / 7) * (Real.log K +
      (13 / 12) * Real.log ((a : ℝ) * b * c))) := ⟨_, rfl⟩
  set M : ℕ := ⌈B⌉₊ with hM
  refine ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod
    ((Set.finite_Iic M).prod (Set.finite_Iic M)))).subset ?_
  rintro ⟨x, y, m, n⟩ hmem
  simp only [Set.mem_ofPred_eq] at hmem
  obtain ⟨hx, hy, hm, hn, hmn, heq⟩ := hmem
  have hmn' : ¬ (m = 2 ∧ n = 2) := by
    rintro ⟨rfl, rfl⟩; exact hmn rfl
  
  have hsum : b * y ^ m + c = a * x ^ n := by omega
  have hA0 : 0 < b * y ^ m := Nat.mul_pos hb (pow_pos (by omega) m)
  
  have hmain := abc_gcd (by norm_num) (by linarith) hab (A := b * y ^ m) (B := c)
    (C := a * x ^ n) (P := a * b * x * y) hA0 hc hsum (by positivity) (by
      intro p hp hdvd
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 a) x) y
        · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h2) _
      · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 b) x) y
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h2) _) y)
  push_cast at hmain
  have hexp : (1 : ℝ) + 1 / 12 = 13 / 12 := by norm_num
  rw [hexp] at hmain
  
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx.le
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy.le
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hxn : (x : ℝ) ^ n ≤ (a : ℝ) * x ^ n := by
    have : (0 : ℝ) ≤ (x : ℝ) ^ n := by positivity
    nlinarith
  have hym : (y : ℝ) ^ m ≤ (a : ℝ) * x ^ n := by
    have h1 : (y : ℝ) ^ m ≤ (b : ℝ) * y ^ m := by
      have : (0 : ℝ) ≤ (y : ℝ) ^ m := by positivity
      nlinarith
    have h2 : (b : ℝ) * y ^ m ≤ (a : ℝ) * x ^ n := by
      have := congrArg (Nat.cast : ℕ → ℝ) hsum
      push_cast at this
      linarith
    linarith
  have hH := pillai_real (H := (a : ℝ) * x ^ n) (K := K) (a := a) (b := b) (c := c) (x := x) (y := y)
    (m := m) (n := n) (by omega) (by omega) hmn' haR hbR hcR hxR hyR hK1 hxn hym
    (by linarith [hmain])
  rw [← hB] at hH
  have hHM : a * x ^ n ≤ M := by
    have : ((a * x ^ n : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      exact hH.trans (Nat.le_ceil B)
    exact_mod_cast this
  
  have hxle : x ≤ a * x ^ n :=
    (Nat.le_self_pow (by omega) x).trans (Nat.le_mul_of_pos_left _ ha)
  have hyle : y ≤ a * x ^ n := by
    have h1 : y ≤ y ^ m := Nat.le_self_pow (by omega) y
    have h2 : y ^ m ≤ b * y ^ m := Nat.le_mul_of_pos_left _ hb
    omega
  have hnle : n ≤ a * x ^ n := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ x ^ n := Nat.pow_le_pow_left hx n
    exact (h1.le.trans h2).trans (Nat.le_mul_of_pos_left _ ha)
  have hmle : m ≤ a * x ^ n := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ y ^ m := Nat.pow_le_pow_left hy m
    have h3 : y ^ m ≤ b * y ^ m := Nat.le_mul_of_pos_left _ hb
    omega
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hxle.trans hHM, hyle.trans hHM, hmle.trans hHM, hnle.trans hHM⟩

end PillaiFromAlpoge
