import Mathlib

theorem Conjectures.Goldbach.Gs09NullSubgroup : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ b : ℕ, ¬ r ∣ b → (Q r a=Q r b ↔ a^(r-1) % (r^2)=b^(r-1) % (r^2))) := by
  intro Q r a hr ha b hb
  unfold Q
  have digit (x : ℕ) (hx : ¬ r ∣ x) :
      x^(r-1) % (r^2) = 1 + r * (((x^(r-1)-1)/r) % r) := by
    have h : x^(r-1) % r = 1 :=
      Eq.trans (Nat.ModEq.pow_card_sub_one_eq_one hr (hr.coprime_iff_not_dvd.mpr hx).symm)
        (Nat.mod_eq_of_lt hr.one_lt)
    have e := Nat.mod_add_div (x^(r-1)) r
    rw [h] at e
    have d : x^(r-1)-1 = r * (x^(r-1)/r) := by omega
    rw [pow_two, Nat.mod_mul, h, d, Nat.mul_div_cancel_left _ hr.pos]
  simp only [digit a ha, digit b hb, Nat.add_right_inj, Nat.mul_right_inj hr.ne_zero]
