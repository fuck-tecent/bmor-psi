import Mathlib

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes

open Finset

noncomputable section

def form (first second : ℕ) := 1 * first ^ 2 + 1 * second ^ 2

def value (point : ℕ × ℤ) := form point.1 point.2.natAbs

def pairs (bound : ℝ) (modulus residue : ℕ) :=
  (Icc 1 ⌊bound⌋₊ ×ˢ Icc (-(⌊bound⌋₊ : ℤ)) (⌊bound⌋₊ : ℤ)).filter
    (fun point => value point ≤ ⌊bound⌋₊ ∧ value point % modulus = residue % modulus)

def points (bound : ℝ) (modulus residue : ℕ) :=
  (pairs bound modulus residue).filter (fun point => Nat.Prime point.1)

theorem value_eq (point : ℕ × ℤ) : value point = point.1 ^ 2 + point.2.natAbs ^ 2 := by
  simp [value, form]

theorem value_large {point : ℕ × ℤ} (hp : point.1.Prime) : 4 ≤ value point := by
  rw [value_eq]
  nlinarith [hp.two_le]

theorem value_le {bound : ℝ} {modulus residue : ℕ} {point : ℕ × ℤ}
    (hp : point ∈ points bound modulus residue) : (value point : ℝ) ≤ bound := by
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  have hle := (mem_filter.mp hmem).2.1
  have hpos := value_large hprime
  exact (Nat.le_floor_iff' (by omega)).mp hle

theorem same_first {left right : ℕ × ℤ} (heq : value left = value right)
    (hfst : left.1 = right.1) : left = right ∨ left = (right.1, -right.2) := by
  rw [value_eq, value_eq, hfst] at heq
  have habs : left.2.natAbs = right.2.natAbs :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_left_cancel heq)
  rcases Int.natAbs_eq_natAbs_iff.mp habs with hs | hs
  · exact Or.inl (Prod.ext hfst hs)
  · exact Or.inr (Prod.ext hfst hs)

theorem first_card_le (family : Finset (ℕ × ℤ)) (target : ℕ)
    (hall : ∀ point ∈ family, value point = target) :
    family.card ≤ (family.image Prod.fst).card * 2 := by
  calc
    _ = ∑ first ∈ family.image Prod.fst, (family.filter fun point => point.1 = first).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ _first ∈ family.image Prod.fst, 2 := by
      refine sum_le_sum fun first hf => ?_
      obtain ⟨right, hr, rfl⟩ := mem_image.mp hf
      have hsub : (family.filter fun point => point.1 = right.1) ⊆
          {right, (right.1, -right.2)} := by
        intro left hl
        obtain ⟨hm, he⟩ := mem_filter.mp hl
        simpa only [mem_insert, mem_singleton] using
          same_first ((hall left hm).trans (hall right hr).symm) he
      exact (card_le_card hsub).trans card_le_two
    _ = _ := by simp

set_option maxHeartbeats 800000 in
theorem two_squares {prime exponent : ℕ} {first second third fourth : ℤ}
    (hp : prime.Prime) (hodd : prime ≠ 2)
    (hfirst : 0 < first) (hsecond : 0 ≤ second) (hthird : 0 < third) (hfourth : 0 ≤ fourth)
    (hleft : first ^ 2 + second ^ 2 = (prime : ℤ) ^ exponent)
    (hright : third ^ 2 + fourth ^ 2 = (prime : ℤ) ^ exponent)
    (hf : ¬(prime : ℤ) ∣ first) (ht : ¬(prime : ℤ) ∣ third) :
    first = third ∨ first = fourth := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have htwo : ¬(prime : ℤ) ∣ 2 := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hodd
  have hprod : (prime : ℤ) ^ exponent ∣
      (first * third + second * fourth) * (first * third - second * fourth) := by
    refine ⟨first ^ 2 - fourth ^ 2, ?_⟩
    linear_combination first ^ 2 * hright - fourth ^ 2 * hleft
  have hupper : first * third + second * fourth ≤ (prime : ℤ) ^ exponent := by
    nlinarith [sq_nonneg (first - third), sq_nonneg (second - fourth)]
  have hpos := mul_pos hfirst hthird
  have hnonneg := mul_nonneg hsecond hfourth
  rcases hupper.eq_or_lt with he | hlt
  · left
    nlinarith [sq_nonneg (second - fourth), sq_nonneg (first - third)]
  by_cases hplus : (prime : ℤ) ∣ first * third + second * fourth
  · have hminus : ¬(prime : ℤ) ∣ first * third - second * fourth := by
      intro hd
      have hbad : (prime : ℤ) ∣ 2 * (first * third) := by
        convert dvd_add hplus hd using 1
        ring
      exact (hpi.dvd_or_dvd ((hpi.dvd_or_dvd hbad).resolve_left htwo)).elim hf ht
    have hd := hpi.pow_dvd_of_dvd_mul_right exponent hminus hprod
    have hlower := Int.le_of_dvd (by omega : 0 < first * third + second * fourth) hd
    omega
  · have hd := hpi.pow_dvd_of_dvd_mul_left exponent hplus hprod
    have heq : first * third - second * fourth = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      omega
    right
    rcases lt_trichotomy first fourth with hlt | he | hgt
    · have hmore : third < second := by nlinarith
      nlinarith
    · exact he
    · have hmore : second < third := by nlinarith
      nlinarith

theorem first_choices {prime exponent : ℕ} {left right : ℕ × ℤ}
    (hp : prime.Prime) (hodd : prime ≠ 2)
    (hleft : value left = prime ^ exponent) (hright : value right = prime ^ exponent)
    (hl : left.1.Prime) (hr : right.1.Prime) (hlp : left.1 ≠ prime) (hrp : right.1 ≠ prime) :
    left.1 = right.1 ∨ left.1 = right.2.natAbs := by
  rw [value_eq] at hleft hright
  have hlf : ¬prime ∣ left.1 := mt (Nat.prime_dvd_prime_iff_eq hp hl).mp (Ne.symm hlp)
  have hrf : ¬prime ∣ right.1 := mt (Nat.prime_dvd_prime_iff_eq hp hr).mp (Ne.symm hrp)
  have result := two_squares (exponent := exponent) (first := left.1)
    (second := left.2.natAbs) (third := right.1) (fourth := right.2.natAbs) hp hodd
    (by exact_mod_cast hl.pos) (by positivity) (by exact_mod_cast hr.pos) (by positivity)
    (by exact_mod_cast hleft) (by exact_mod_cast hright)
    (by exact_mod_cast hlf) (by exact_mod_cast hrf)
  exact_mod_cast result

theorem four_dvd_first {first second : ℕ} (hd : 4 ∣ first ^ 2 + second ^ 2) : 2 ∣ first := by
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod second] at hm
  by_contra hodd
  have hf : first % 4 = 1 ∨ first % 4 = 3 := by omega
  have hs := Nat.mod_lt second (by decide : 0 < 4)
  rcases hf with hf | hf <;> rw [hf] at hm <;> interval_cases second % 4 <;> norm_num at hm

theorem power_card_le {prime exponent : ℕ} (hp : prime.Prime) (hk : 2 ≤ exponent)
    (family : Finset (ℕ × ℤ)) (hall : ∀ point ∈ family, value point = prime ^ exponent)
    (hprime : ∀ point ∈ family, point.1.Prime) : family.card ≤ 6 := by
  suffices hcard : (family.image Prod.fst).card ≤ 3 by
    exact (first_card_le family _ hall).trans (Nat.mul_le_mul_right 2 hcard)
  by_cases hex : ∃ point ∈ family, point.1 ≠ prime
  · obtain ⟨right, hr, hrp⟩ := hex
    have hodd : prime ≠ 2 := by
      rintro rfl
      have hd : 4 ∣ right.1 ^ 2 + right.2.natAbs ^ 2 := by
        rw [← value_eq, hall right hr]
        exact pow_dvd_pow 2 hk
      exact hrp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime right hr)).mp
        (four_dvd_first hd)).symm
    have hsub : family.image Prod.fst ⊆ {prime, right.1, right.2.natAbs} := by
      intro first hf
      obtain ⟨left, hl, rfl⟩ := mem_image.mp hf
      simp only [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.mpr fun hlp => first_choices hp hodd (hall left hl)
        (hall right hr) (hprime left hl) (hprime right hr) hlp hrp
    exact (card_le_card hsub).trans card_le_three
  · push Not at hex
    have hsub : family.image Prod.fst ⊆ {prime} := by
      intro first hf
      obtain ⟨point, hmem, rfl⟩ := mem_image.mp hf
      exact mem_singleton.mpr (hex point hmem)
    exact (card_le_card hsub).trans (by simp)

theorem prime_first_eq {left right : ℕ × ℤ} (heq : value left = value right)
    (hp : (value right).Prime) (hl : left.1.Prime) (hr : right.1.Prime)
    (hl2 : left.1 ≠ 2) (hr2 : right.1 ≠ 2) : left.1 = right.1 := by
  have hodd : value right ≠ 2 := by have := value_large hr; omega
  have hlt (point : ℕ × ℤ) (hf : point.1.Prime) : point.1 < value point := by
    rw [value_eq]
    nlinarith [hf.two_le]
  have hlp : left.1 ≠ value right := by rw [← heq]; exact (hlt left hl).ne
  rcases first_choices (exponent := 1) hp hodd (by simpa using heq) (by simp)
      hl hr hlp (hlt right hr).ne with he | he
  · exact he
  · have hmod := hp.eq_two_or_odd.resolve_left hodd
    rw [value_eq, ← he, Nat.add_mod, Nat.pow_mod, Nat.pow_mod left.1,
      hr.eq_two_or_odd.resolve_left hr2, hl.eq_two_or_odd.resolve_left hl2] at hmod
    norm_num at hmod

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes
