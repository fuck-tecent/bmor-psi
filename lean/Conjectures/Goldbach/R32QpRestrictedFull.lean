import Mathlib.Algebra.Field.ZMod

theorem Conjectures.Goldbach.R32QpRestrictedFull : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p → ∀ c : ZMod p,
      ∃ x y : ZMod p, Q p x ∧ Q p y ∧ x ≠ y ∧ x + y = c) := by
  dsimp only
  intro p _ hp hp5 c
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by omega⟩
  by_cases hc : c = 0
  · subst c
    exact ⟨1, -1, Or.inl isUnit_one, Or.inl isUnit_one.neg,
      ZMod.neg_one_ne_one.symm, add_neg_cancel 1⟩
  · exact ⟨0, c, Or.inr ⟨p, hp, dvd_rfl, ZMod.natCast_self p⟩,
      Or.inl (isUnit_iff_ne_zero.mpr hc), Ne.symm hc, zero_add c⟩
