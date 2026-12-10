import Mathlib

theorem Conjectures.Goldbach.R32QnCardGePhi : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → Nat.totient n ≤ (Finset.univ.filter (Q n)).card) := by
  classical
  dsimp only
  intro n _ _
  rw [← ZMod.card_units_eq_totient n, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun u : (ZMod n)ˣ => (u : ZMod n))
  · intro u _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl u.isUnit
  · exact Units.val_injective.injOn
