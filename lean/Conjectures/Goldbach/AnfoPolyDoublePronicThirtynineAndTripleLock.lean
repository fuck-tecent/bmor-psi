import Mathlib

theorem Conjectures.Goldbach.AnfoPolyDoublePronicThirtynineAndTripleLock : (by
  classical
  exact
    (¬ ∃ p m : ℕ, p.Prime ∧ p + 2 * m * (m + 1) = 39) ∧
    (∀ n p m : ℕ, 2 ≤ n → 3 ∣ (2 * n + 1) → p.Prime →
      p + 3 * m * (m + 1) = 2 * n + 1 → p = 3 ∧ 3 * m * (m + 1) + 3 = 2 * n + 1) ∧
    (¬ ∃ p m : ℕ, p.Prime ∧ p + 3 * m * (m + 1) = 15)) := by
  have lock {p m t : ℕ} (hp : p.Prime) (ht : 3 ∣ t)
      (he : p + 3 * m * (m + 1) = t) : p = 3 := by
    have hdiv : 3 ∣ 3 * m * (m + 1) := ⟨m * (m + 1), Nat.mul_assoc _ _ _⟩
    have hp3 : 3 ∣ p := by omega
    exact ((Nat.dvd_prime hp).mp hp3).resolve_left (by decide) |>.symm
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, m, hp, he⟩
    have hm : m < 4 := by
      by_contra! h
      have hb : 2 * 4 * (4 + 1) ≤ 2 * m * (m + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.succ_le_succ h)
      omega
    have heq : p = 39 - 2 * m * (m + 1) := by omega
    rw [heq] at hp
    interval_cases m <;> norm_num at hp
  · intro n p m _ ht hp he
    have hp3 := lock hp ht he
    exact ⟨hp3, by omega⟩
  · rintro ⟨p, m, hp, he⟩
    have hp3 := lock hp (show 3 ∣ (15 : ℕ) by decide) he
    subst p
    rw [Nat.mul_assoc] at he
    by_cases h : m ≤ 1
    · have hb : m * (m + 1) ≤ 1 * (1 + 1) :=
        Nat.mul_le_mul h (Nat.succ_le_succ h)
      omega
    · have hm : 2 ≤ m := by omega
      have hb : 2 * (2 + 1) ≤ m * (m + 1) :=
        Nat.mul_le_mul hm (Nat.succ_le_succ hm)
      omega
