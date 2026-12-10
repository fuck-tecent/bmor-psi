import Mathlib

namespace KcShiftTuple

/-- For two distinct forms, a common rough prime of their divisor moduli would
divide the fixed determinant N (b - a). This permits use of the product modulus
in the two-multiplier sieve calculation of Section 10.4. -/
theorem coprime_pair_moduli {a b q h k : ℕ} {N : ℤ} (hN : N ≠ 0) (hab : a ≠ b)
    (hh : (h : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)
    (hk : (k : ℤ) ∣ (b : ℤ) * (q : ℤ) + N)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ h → max N.natAbs ((b : ℤ) - a).natAbs < p) :
    h.Coprime k := by
  apply Nat.coprime_of_dvd
  intro p hp hph hpk
  have h1 := (Int.natCast_dvd_natCast.mpr hph).trans hh
  have h2 := (Int.natCast_dvd_natCast.mpr hpk).trans hk
  have hdet : (p : ℤ) ∣ N * ((b : ℤ) - a) := by
    convert dvd_sub (dvd_mul_of_dvd_right h1 (b : ℤ)) (dvd_mul_of_dvd_right h2 (a : ℤ)) using 1
    ring
  have hsize := hrough p hp hph
  have hdiv := Int.ofNat_dvd_left.mp hdet
  rw [Int.natAbs_mul] at hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact (not_le_of_gt ((le_max_left _ _).trans_lt hsize))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h)
  · have hne : (b : ℤ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hsize))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h)

end KcShiftTuple
