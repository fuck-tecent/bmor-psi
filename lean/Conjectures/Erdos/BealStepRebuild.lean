import Mathlib

theorem Conjectures.Erdos.BealStepRebuild : ((let sum3 := fun X Y Z : ℕ => X+Y=Z ∨ X+Z=Y ∨ Y+Z=X; ∀ a b c d U : ℕ, sum3 (a^5) (b^11) (c^3) → a^5 ≤ U → c^3 ≤ U → U < d^15 → (d ∣ a → c ∈ (Finset.range (d^5)).filter (fun r => (r^3) % (d^5) = (b^11) % (d^5) ∨ d^5 ∣ r^3+b^11)) ∧ (d ∣ c → a ∈ (Finset.range (d^3)).filter (fun r => (r^5) % (d^3) = (b^11) % (d^3) ∨ d^3 ∣ r^5+b^11)))) := by
  dsimp only
  intro a b c d U h ha hc hu
  have key (X Y Z M : ℕ) (hx : M ∣ X)
      (hh : X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) :
      Z % M = Y % M ∨ M ∣ Z + Y := by
    rcases hh with h1 | h2 | h3
    · left
      rw [← h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hx, zero_add, Nat.mod_mod]
    · left
      rw [← h2, Nat.add_mod, Nat.mod_eq_zero_of_dvd hx, zero_add, Nat.mod_mod]
    · right
      rwa [add_comm, h3]
  constructor
  · intro hda
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      by_contra! hn
      have hh := Nat.pow_le_pow_left hn 3
      rw [← pow_mul] at hh
      exact (not_lt_of_ge (hh.trans hc)) hu
    · exact key _ _ _ _ (pow_dvd_pow_of_dvd hda 5) h
  · intro hdc
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      by_contra! hn
      have hh := Nat.pow_le_pow_left hn 5
      rw [← pow_mul] at hh
      exact (not_lt_of_ge (hh.trans ha)) hu
    · apply key _ _ _ _ (pow_dvd_pow_of_dvd hdc 3)
      rcases h with h | h | h
      · exact Or.inr (Or.inr ((add_comm _ _).trans h))
      · exact Or.inr (Or.inl ((add_comm _ _).trans h))
      · exact Or.inl ((add_comm _ _).trans h)
