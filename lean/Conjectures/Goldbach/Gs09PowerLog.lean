import Mathlib

theorem Conjectures.Goldbach.Gs09PowerLog : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ j : ℕ, Q r (a^j)=(j*Q r a) % r) := by
  intro Q r a hr ha j
  let q := (a^(r-1)-1)/r
  have h := Nat.ModEq.pow_card_sub_one_eq_one hr (hr.coprime_iff_not_dvd.mpr ha).symm
  change a^(r-1) % r = 1 % r at h
  rw [Nat.mod_eq_of_lt hr.one_lt] at h
  have hx : a^(r-1) = 1 + r*q := by
    have e := Nat.mod_add_div (a^(r-1)) r
    rw [h] at e
    have d : a^(r-1)-1 = r*(a^(r-1)/r) := by omega
    unfold q
    rw [d, Nat.mul_div_cancel_left _ hr.pos]
    exact e.symm
  have expand (n : ℕ) : ∃ k : ℕ, (a^(r-1))^n = 1 + r*(n*q+r*k) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+(n*q+r*k)*q, ?_⟩
      rw [pow_succ, hk, hx]
      ring
  obtain ⟨k,hk⟩ := expand j
  change (( (a^j)^(r-1)-1)/r) % r = (j*(q % r)) % r
  rw [← pow_mul, Nat.mul_comm j (r-1), pow_mul, hk, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ hr.pos, Nat.add_mul_mod_self_left, Nat.mul_mod_mod]
