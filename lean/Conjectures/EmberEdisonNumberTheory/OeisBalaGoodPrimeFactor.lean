import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md#2-primes-not-dividing-d
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaGoodPrimeFactor : (∀ (p e : ℕ) (f : ℚ) (j : ℤ), p.Prime → (¬ p ∣ f.den) →
      (((j : ℚ) + f = 0 ∨ (e : ℤ) ≤ padicValRat p ((j : ℚ) + f)) ↔
        (p : ℤ)^e ∣ j * f.den + f.num)) := by
  intro p e f j hp hden
  letI : Fact p.Prime := ⟨hp⟩
  let z : ℤ := j * f.den + f.num
  have hre : (j : ℚ) + f = (z : ℚ) / (f.den : ℚ) := by
    simpa only [z, Rat.num_intCast, Rat.den_intCast, Int.natCast_one, one_mul,
      Rat.divInt_eq_div, Int.cast_natCast] using Rat.add_num_den (j : ℚ) f
  have hd : (f.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz f
  by_cases hz : z = 0
  · change ((j : ℚ) + f = 0 ∨ _) ↔ (p : ℤ)^e ∣ z
    simp [hre, hz]
  have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  change ((j : ℚ) + f = 0 ∨ _) ↔ (p : ℤ)^e ∣ z
  rw [hre, or_iff_right (div_ne_zero hzQ hd), padicValRat.div hzQ hd, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero, padicValRat.of_int]
  exact_mod_cast (show e ≤ padicValInt p z ↔ (p : ℤ)^e ∣ z from
    ((padicValInt_dvd_iff (p := p) e z).trans (or_iff_right hz)).symm)
