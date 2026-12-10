import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.R32QnTwoPower : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (k : ℕ), 1 ≤ k → ∀ c : ZMod (2 ^ k),
      ∃ x y : ZMod (2 ^ k), Q (2 ^ k) x ∧ Q (2 ^ k) y ∧ x + y = c) := by
  classical
  intro Q k hk c
  haveI : NeZero (2 ^ k) := ⟨(Nat.pow_pos (a := 2) (n := k) (by omega)).ne'⟩
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hisUnit_odd : ∀ x : ZMod (2 ^ k), x.val % 2 = 1 → IsUnit x := by
    intro x hodd
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    have hcop2 : Nat.Coprime x.val 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
    exact hcop2.pow_right k
  by_cases hpar : c.val % 2 = 0
  · refine ⟨1, c - 1, Or.inl isUnit_one, Or.inl ?_, by ring⟩
    apply hisUnit_odd
    have h1 : ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k)) = -1 := by
      have hadd : ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k)) + ((1 : ℕ) : ZMod (2 ^ k)) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hpos, ZMod.natCast_self]
      simpa using eq_neg_of_add_eq_zero_left hadd
    rw [sub_eq_add_neg, ← h1, ZMod.val_add, ZMod.val_natCast_of_lt (by omega),
      Nat.mod_mod_of_dvd _ h2dvd]
    rcases h2dvd with ⟨r, hr⟩
    omega
  · refine ⟨2, c - 2, Or.inr ⟨2, Nat.prime_two, h2dvd, rfl⟩, Or.inl ?_, by ring⟩
    apply hisUnit_odd
    have h2le : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have h2 : ((2 ^ k - 2 : ℕ) : ZMod (2 ^ k)) = -2 := by
      have hadd : ((2 ^ k - 2 : ℕ) : ZMod (2 ^ k)) + ((2 : ℕ) : ZMod (2 ^ k)) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel h2le, ZMod.natCast_self]
      simpa using eq_neg_of_add_eq_zero_left hadd
    rw [sub_eq_add_neg, ← h2, ZMod.val_add, ZMod.val_natCast_of_lt (by omega),
      Nat.mod_mod_of_dvd _ h2dvd]
    rcases h2dvd with ⟨r, hr⟩
    omega
