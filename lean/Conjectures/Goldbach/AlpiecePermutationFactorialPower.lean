import Mathlib

theorem Conjectures.Goldbach.AlpiecePermutationFactorialPower : (by
  classical
  exact
    ∀ {d : ℕ} (π : Equiv.Perm (Fin d)), π ^ d.factorial = 1) := by
  intro d π
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] using (show π ^ Nat.card (Equiv.Perm (Fin d)) = 1 from pow_card_eq_one')
