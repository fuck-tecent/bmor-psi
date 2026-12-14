import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Setup

/-! Quadratic reciprocity for the two residue classes in the sieve. -/

namespace HBArtin

theorem nonsquare {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (h : p % 120 = 53 ∨ p % 120 = 77) (i : Fin 3) :
    ¬ IsSquare (base i : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 120)]
    rcases h with h | h <;> rw [h]
  rcases base_mem i with hi | hi | hi
  · rw [hi, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2),
      ← Nat.mod_mod_of_dvd p (by decide : 8 ∣ 120)]
    rcases h with h | h <;> rw [h] <;> decide
  · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [hi, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2),
      ← ZMod.natCast_zmod_val (p : ZMod 3), ZMod.val_natCast,
      ← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 120)]
    rcases h with h | h <;> rw [h, isSquare_iff_exists_sq] <;> decide
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [hi, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 5 ≠ 2),
      ← ZMod.natCast_zmod_val (p : ZMod 5), ZMod.val_natCast,
      ← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 120)]
    rcases h with h | h <;> rw [h, isSquare_iff_exists_sq] <;> decide

end HBArtin
