import Mathlib

theorem Conjectures.Erdos.Beal55OrderWitness : (∀ p : ℕ, Nat.Prime p → 7 ≤ p → p % 3 = 2 → (p % 5 = 2 ∨ p % 5 = 3) →
  p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧
  (orderOf (5 : ZMod p) ≠ p - 1 →
    ∃ r : ℕ, Nat.Prime r ∧ 7 ≤ r ∧ r ∣ (p - 1) ∧
      (5 : ZMod p) ^ ((p - 1) / r) = 1)) := by
  intro p hp hp7 h3 h5
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 : (5 : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 5 (by omega)
  refine ⟨by omega, by omega, fun ho => ?_⟩
  obtain ⟨r, hr, hd, hrp⟩ := Nat.exists_prime_and_dvd_and_dvd_div
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)) ho
  have he := orderOf_dvd_iff_pow_eq_one.mp hrp
  refine ⟨r, hr, ?_, hd, he⟩
  by_contra h
  have hr2 : r = 2 := by
    interval_cases r <;> first | rfl | omega | norm_num at hr
  subst r
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  rw [show (p-1)/2 = p/2 by omega] at he
  have hs : IsSquare ((5 : ℕ) : ZMod p) := by
    simpa using (ZMod.euler_criterion p h0).mpr he
  have hb := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
    (by decide) (by omega)).mpr hs
  rw [← ZMod.natCast_mod p 5] at hb
  obtain ⟨x,hx⟩ := hb
  rcases h5 with h5 | h5 <;> rw [h5] at hx <;> fin_cases x <;> revert hx <;> decide
