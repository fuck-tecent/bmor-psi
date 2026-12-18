import Mathlib.FieldTheory.Finite.Basic

theorem Conjectures.Goldbach.Gs09PowerDigit : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → a^(r-1) % (r^2) = 1+r*Q r a) := by
  intro Q r a hr ha
  let x := a ^ (r - 1)
  have h : x % r = 1 := by
    have hm : x % r = 1 % r := (Nat.ModEq.pow_card_sub_one_eq_one hr
      (hr.coprime_iff_not_dvd.mpr ha).symm)
    exact hm.trans (Nat.mod_eq_of_lt hr.one_lt)
  have hd : x - 1 = r * (x / r) := by
    have he := Nat.mod_add_div x r
    omega
  change x % (r ^ 2) = 1 + r * (((x - 1) / r) % r)
  rw [pow_two, Nat.mod_mul, h, hd, Nat.mul_div_cancel_left _ hr.pos]
