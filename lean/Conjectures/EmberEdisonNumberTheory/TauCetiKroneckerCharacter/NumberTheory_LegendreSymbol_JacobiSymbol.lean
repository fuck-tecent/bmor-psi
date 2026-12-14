import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Conjectures.EmberEdisonNumberTheory.TauCetiKroneckerCharacter.NumberTheory_LegendreSymbol_ZModChar

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/LegendreSymbol/JacobiSymbol.lean
-/

section

open ZMod

namespace TauCeti


 
private theorem jacobiSym_natCast_eq_of_dvd_add (a : ℕ) {b b' : ℕ} (hb : Odd b)
    (h : 4 * a ∣ b + b') : jacobiSym a b' = jacobiSym a b := by
  have h4 : 4 ∣ b + b' := (dvd_mul_right 4 _).trans h
  have hb' : Odd b' := Nat.odd_iff.2 (by have := Nat.odd_iff.1 hb; omega)
  rcases eq_or_ne a 0 with rfl | ha₀
  · rw [mul_zero, zero_dvd_iff] at h
    exact absurd (Nat.eq_zero_of_add_eq_zero_right h) hb.pos.ne'
  obtain ⟨e, a', ha₁', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha₀ 2 (by decide)
  have ha₁ : Odd a' := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ha₁')
  
  push_cast
  simp only [jacobiSym.mul_left, jacobiSym.pow_left]
  rw [jacobiSym.at_two hb, jacobiSym.at_two hb', jacobiSym.quadratic_reciprocity' ha₁ hb,
    jacobiSym.quadratic_reciprocity' ha₁ hb']
  
  have h₈ : χ₈ b' ^ e = χ₈ b ^ e := by
    rcases e with - | e
    · rw [pow_zero, pow_zero]
    · refine congrArg (· ^ (e + 1)) (χ₈_natCast_eq_of_dvd_add (dvd_trans ?_ h))
      exact ⟨2 ^ e * a', by rw [pow_succ]; ring⟩
  
  have hqr : qrSign b' a' = χ₄ a' * qrSign b a' := by
    rw [qrSign, qrSign, χ₄_natCast_eq_neg_of_dvd_add (dvd_trans (dvd_mul_right 4 _) h),
      jacobiSym.neg _ ha₁]
  have hJ : jacobiSym b' a' = χ₄ a' * jacobiSym b a' := by
    rw [← jacobiSym.neg _ ha₁]
    have hdvd : (a' : ℤ) ∣ b + b' := by
      exact_mod_cast dvd_trans ⟨4 * 2 ^ e, by ring⟩ h
    refine jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ?_).eq
    rw [← neg_add']
    exact hdvd.neg_right
  rw [h₈, hqr, hJ, mul_mul_mul_comm (χ₄ a' : ℤ), χ₄_natCast_mul_self ha₁, one_mul]




 
theorem jacobiSym_eq_sign_mul_of_dvd_add (a : ℤ) {b b' : ℕ} (hb : Odd b)
    (h : 4 * a.natAbs ∣ b + b') : jacobiSym a b' = a.sign * jacobiSym a b := by
  have h4 : 4 ∣ b + b' := (dvd_mul_right 4 _).trans h
  have hb' : Odd b' := Nat.odd_iff.2 (by have := Nat.odd_iff.1 hb; omega)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = -n := ⟨a.natAbs, by omega⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast] at h
    rw [jacobiSym.neg _ hb, jacobiSym.neg _ hb', jacobiSym_natCast_eq_of_dvd_add n hb h,
      χ₄_natCast_eq_neg_of_dvd_add (dvd_trans (dvd_mul_right 4 _) h),
      Int.sign_eq_neg_one_of_neg ha]
    ring
  · rw [Int.natAbs_zero, mul_zero, zero_dvd_iff] at h
    exact absurd (Nat.eq_zero_of_add_eq_zero_right h) hb.pos.ne'
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.natAbs, by omega⟩
    rw [Int.natAbs_natCast] at h
    rw [jacobiSym_natCast_eq_of_dvd_add n hb h, Int.sign_eq_one_of_pos ha, one_mul]




 
theorem jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one {a : ℤ} (ha : a % 4 = 1) {b : ℕ}
    (hb : Odd b) : jacobiSym a b = jacobiSym b a.natAbs := by
  rcases Int.natAbs_eq a with h | h
  · rw [h, Int.natAbs_natCast]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hb
  · have h3 : a.natAbs % 4 = 3 := by omega
    have hodd : Odd a.natAbs := Nat.odd_iff.mpr (by omega)
    
    rw [h, Int.natAbs_neg, Int.natAbs_natCast, jacobiSym.neg _ hb,
      jacobiSym.quadratic_reciprocity hodd hb, pow_mul,
      Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), χ₄_eq_neg_one_pow (Nat.odd_iff.mp hb)]
    simp [← mul_assoc, ← mul_pow]


 
theorem jacobiSym_mod_natAbs_of_emod_four_eq_zero {a : ℤ} (ha : a % 4 = 0) {b : ℕ}
    (hb : Odd b) : jacobiSym a b = jacobiSym a (b % a.natAbs) := by
  obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  have hb' : Odd (b % (4 * c).natAbs) :=
    hb.mod_even (by rw [Int.natAbs_mul]; exact (even_two_mul 2).mul_right _)
  rw [← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb),
    ← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb'), Int.mul_ediv_cancel_left _ four_ne_zero,
    jacobiSym.mod_right c hb, Int.natAbs_mul]
  simp only [Int.reduceAbs]


 
theorem jacobiSym_eq_sign_mul_of_emod_four_eq_zero {a : ℤ} (ha : a % 4 = 0) {b b' : ℕ}
    (hb : Odd b) (h : a.natAbs ∣ b + b') :
    jacobiSym a b' = a.sign * jacobiSym a b := by
  obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  have h4 : 4 ∣ b + b' := by
    refine dvd_trans ?_ h
    rw [Int.natAbs_mul]
    exact dvd_mul_right 4 _
  have hb' : Odd b' := Nat.odd_iff.2 (by have := Nat.odd_iff.1 hb; omega)
  rw [← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb),
    ← jacobiSym.div_four_left ha (Nat.odd_iff.mp hb'), Int.mul_ediv_cancel_left _ four_ne_zero,
    Int.sign_mul, Int.sign_eq_one_of_pos four_pos, one_mul]
  exact jacobiSym_eq_sign_mul_of_dvd_add c hb (by rwa [Int.natAbs_mul] at h)


 
theorem jacobiSym_sq_mul_of_isCoprime {x : ℤ} {b : ℕ} (hx : IsCoprime x b) (y : ℤ) :
    jacobiSym (x ^ 2 * y) b = jacobiSym y b := by
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hx), one_mul]


 
theorem jacobiSym_mul_pow_two_mul_mul_of_isCoprime {x : ℤ} {b : ℕ} (hx : IsCoprime x b)
    (s y : ℤ) (k : ℕ) : jacobiSym (s * (x ^ (2 * k) * y)) b = jacobiSym (s * y) b := by
  rw [show s * (x ^ (2 * k) * y) = (x ^ k) ^ 2 * (s * y) by ring,
    jacobiSym_sq_mul_of_isCoprime hx.pow_left]

 
private theorem exists_odd_jacobiSym_eq_neg_one {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ n : ℕ, Odd n ∧ jacobiSym a n = -1 := by
  rw [Int.isSquare_iff_nonneg_even_factorization] at ha
  push Not at ha
  by_cases hneg : a < 0
  · 
    have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr hneg.ne
    refine ⟨4 * a.natAbs - 1, Nat.odd_iff.mpr (by omega), ?_⟩
    rw [jacobiSym_eq_sign_mul_of_dvd_add a odd_one (by rw [Nat.add_sub_cancel' (by omega)]),
      jacobiSym.one_right, mul_one, Int.sign_eq_neg_one_of_neg hneg]
  obtain ⟨q, hq, hv⟩ := ha (not_lt.mp hneg)
  have ha₀ : a ≠ 0 := by rintro rfl; simp at hv
  
  set v := a.natAbs.factorization q
  set b := ordCompl[q] a.natAbs
  have hb : ¬ q ∣ b := Nat.not_dvd_ordCompl hq (Int.natAbs_ne_zero.mpr ha₀)
  have hab : a = (q : ℤ) ^ v * b := by
    rw [← Int.natAbs_of_nonneg (not_lt.mp hneg)]
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self a.natAbs q).symm
  clear_value v b
  have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h ↦ hb (h ▸ dvd_zero q)
  
  have hbn {n : ℕ} (hn : n % (4 * b) = 1) : Odd n ∧ jacobiSym b n = 1 := by
    have hodd : Odd n := Nat.odd_iff.mpr (by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) b), hn])
    exact ⟨hodd, by rw [jacobiSym.mod_right _ hodd, Int.natAbs_natCast, hn, jacobiSym.one_right]⟩
  rcases hq.eq_two_or_odd' with rfl | hq₂
  · 
    have hn : (4 * b + 1) % (4 * b) = 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨4 * b + 1, (hbn hn).1, ?_⟩
    rw [hab, jacobiSym.mul_left, jacobiSym.pow_left, Nat.cast_ofNat, jacobiSym.at_two (hbn hn).1,
      χ₈_nat_mod_eight, show (4 * b + 1) % 8 = 5 by grind, (hbn hn).2]
    simp [hv.neg_one_pow]
  · 
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by rintro rfl; exact absurd hq₂ (by decide)
    obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod q)
      (by rwa [ZMod.ringChar_zmod_n])
    have hcop : q.Coprime (4 * b) := (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h ↦ by
      rcases (Nat.Prime.dvd_mul hq).mp h with h4 | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow (n := 2) h4))
      · exact hb h
    obtain ⟨n, hnq, hnb⟩ := Nat.chineseRemainder hcop c.val 1
    have hn : n % (4 * b) = 1 := by rw [hnb, Nat.mod_eq_of_lt (by omega)]
    refine ⟨n, (hbn hn).1, ?_⟩
    have hn4 : n % 4 = 1 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_right 4 b), hn]
    rw [hab, jacobiSym.mul_left, jacobiSym.pow_left, (hbn hn).2, mul_one,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hn4 hq₂,
      jacobiSym.mod_left' (b := q) (a₂ := (c.val : ℤ)) (by exact_mod_cast hnq),
      ← jacobiSym.legendreSym.to_jacobiSym, (legendreSym.eq_neg_one_iff' q).mpr (by simpa using hc),
      hv.neg_one_pow]


 
theorem exists_prime_jacobiSym_eq_neg_one {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ jacobiSym a p = -1 := by
  obtain ⟨n, hn, h⟩ := exists_odd_jacobiSym_eq_neg_one ha
  obtain ⟨p, hp, hpn, hp'⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
  exact ⟨p, hp, fun h2 ↦ (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (h2 ▸ hpn)), hp'⟩

end TauCeti
