import Mathlib

theorem Conjectures.Goldbach.AnfLemoineEvenTargetLock : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n = p + 2 * q) ↔ (n - 1).Prime)) := by
  intro n hn
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    -- p = 2(n-q)：偶数目标上左端的 p 必为偶素数，故只能 p=2
    have hqle : q ≤ n := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hp_even : p = 2 * (n - q) := by omega
    have hp_eq : p = 2 := by
      rcases hp.eq_two_or_odd' with h | h
      · exact h
      · exfalso
        obtain ⟨k, hk⟩ := h
        omega
    have hq' : q = n - 1 := by omega
    simpa [hq'] using hq
  · intro h
    -- 反向：n-1 素时取 p=2, q=n-1
    exact ⟨2, n - 1, Nat.prime_two, h, by omega⟩
