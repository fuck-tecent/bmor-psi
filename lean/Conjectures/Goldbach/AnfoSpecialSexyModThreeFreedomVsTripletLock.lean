import Mathlib

theorem Conjectures.Goldbach.AnfoSpecialSexyModThreeFreedomVsTripletLock : (by
  classical
  exact
    (∀ p : ℕ, 5 ≤ p → ¬ (p.Prime ∧ (p + 2).Prime ∧ (p + 4).Prime)) ∧
    ((5 : ℕ).Prime ∧ (11 : ℕ).Prime ∧ 5 % 3 = 2 ∧ (7 : ℕ).Prime ∧ (13 : ℕ).Prime ∧ 7 % 3 = 1) ∧
    (∀ p m : ℕ, 1 ≤ m → p ^ 2 < 2 * m ^ 2 → 2 * m ^ 2 < (p + 1) ^ 2 → m ≤ p ∧ p < 2 * m)) := by
  refine ⟨?_, by decide, ?_⟩
  · rintro p hp ⟨a,b,c⟩
    have aux : ∀ n : ℕ, 5 ≤ n → n.Prime → ¬ 3 ∣ n := by
      intro n hn h hd
      rcases (Nat.dvd_prime h).mp hd with h1 | h2 <;> omega
    have ha := aux p hp a
    have hb := aux (p+2) (by omega) b
    have hc := aux (p+4) (by omega) c
    omega
  · intro p m hm h k
    constructor
    · by_contra! e
      nlinarith [Nat.pow_le_pow_left (show p + 1 ≤ m by omega) 2]
    · by_contra! e
      nlinarith [Nat.pow_le_pow_left e 2]
