import Mathlib.Data.Nat.Basic

theorem Conjectures.Goldbach.AcantRomanovS09 : (by
  classical
  exact ∀ n p q k l : ℕ, n=p+2^k → n=q+2^l → k ≠ l → p ≠ q) := by
  intro n p q k l hn hp hkl hpq
  have heq : p + 2^k = q + 2^l := hn.symm.trans hp
  rw [hpq] at heq
  have hpow : 2^k = 2^l := Nat.add_left_cancel heq
  have hkl' : k = l := by
    rcases Nat.lt_trichotomy k l with hlt | heqkl | hgt
    · have hltpow : 2^k < 2^l := Nat.pow_lt_pow_right (by decide) hlt
      exact False.elim (ne_of_lt hltpow hpow)
    · exact heqkl
    · have hgtpow : 2^l < 2^k := Nat.pow_lt_pow_right (by decide) hgt
      exact False.elim (ne_of_gt hgtpow hpow)
  exact hkl hkl'
