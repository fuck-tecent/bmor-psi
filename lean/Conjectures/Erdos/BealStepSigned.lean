import Mathlib.Data.Nat.Basic

theorem beal_residue_add (x y m : ℕ) (hm : m ∣ x) :
    (x + y) % m = y % m := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, Nat.zero_add, Nat.mod_mod]

theorem Conjectures.Erdos.BealStepSigned : ((let sum3 := fun X Y Z : ℕ => X+Y=Z ∨ X+Z=Y ∨ Y+Z=X; ∀ X Y Z M : ℕ, sum3 X Y Z → M ∣ X → (Y % M = Z % M ∨ M ∣ Y+Z))) := by
  change ∀ X Y Z M : ℕ, X + Y = Z ∨ X + Z = Y ∨ Y + Z = X → M ∣ X → (Y % M = Z % M ∨ M ∣ Y + Z)
  intro X Y Z M h hm
  cases h with
  | inl he => exact Or.inl ((beal_residue_add X Y M hm).symm.trans (congrArg (fun t => t % M) he))
  | inr h =>
    cases h with
    | inl he => exact Or.inl ((congrArg (fun t => t % M) he.symm).trans (beal_residue_add X Z M hm))
    | inr he => exact Or.inr (he.symm ▸ hm)
