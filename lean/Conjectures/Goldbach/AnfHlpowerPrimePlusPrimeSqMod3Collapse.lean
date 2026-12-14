import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

theorem Conjectures.Goldbach.AnfHlpowerPrimePlusPrimeSqMod3Collapse : (by
  classical
  exact
    ∀ k : ℕ, 1 ≤ k →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * k + 4 = p + q ^ 2) ↔
        ((6 * k - 5).Prime ∨ ∃ q : ℕ, q.Prime ∧ 6 * k + 1 = q ^ 2))) := by
  intro k hk
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    have square_residue : q ^ 2 % 3 = 0 ∨ q ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have hlt := Nat.mod_lt q (by decide : 0 < 3)
      have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hcases with h | h | h <;> simp [h]
    rcases square_residue with hs | hs
    · have hq3 : q % 3 = 0 := by
        have hlt := Nat.mod_lt q (by decide : 0 < 3)
        rw [Nat.pow_mod] at hs
        have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
        rcases hcases with h | h | h
        · exact h
        · simp [h] at hs
        · simp [h] at hs
      have hqeq : 3 = q := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hq3) |>.resolve_left (by decide)
      subst q
      left
      have hp' : 6 * k - 5 = p := by norm_num at he; omega
      simpa [hp'] using hp
    · have hp3 : p % 3 = 0 := by omega
      have hpeq : 3 = p := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hp3) |>.resolve_left (by decide)
      subst p
      right
      exact ⟨q, hq, by omega⟩
  · rintro (hp | ⟨q, hq, he⟩)
    · exact ⟨6 * k - 5, 3, hp, by decide, by norm_num; omega⟩
    · exact ⟨3, q, by decide, hq, by omega⟩
