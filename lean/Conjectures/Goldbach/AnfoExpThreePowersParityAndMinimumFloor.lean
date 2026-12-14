import Mathlib

theorem Conjectures.Goldbach.AnfoExpThreePowersParityAndMinimumFloor : (by
  classical
  exact
    (∀ p a b c : ℕ, p.Prime → 3 ≤ p → 1 ≤ a → 1 ≤ b → 1 ≤ c →
      Odd (p + 2 ^ a + 2 ^ b + 2 ^ c) ∧ 9 ≤ p + 2 ^ a + 2 ^ b + 2 ^ c) ∧
    (∀ p a b c : ℕ, p.Prime → 3 ≤ p → 1 ≤ a → 1 ≤ b → 1 ≤ c →
      Even (p + 3 ^ a + 2 ^ b + 2 ^ c) ∧ 10 ≤ p + 3 ^ a + 2 ^ b + 2 ^ c) ∧
    (∀ p a b c : ℕ, p.Prime → 3 ≤ p → 1 ≤ a → 1 ≤ b → 1 ≤ c →
      Odd (p + 3 ^ a + 3 ^ b + 2 ^ c) ∧ 11 ≤ p + 3 ^ a + 3 ^ b + 2 ^ c)) := by
  have hEven2 : ∀ n : ℕ, 1 ≤ n → Even (2 ^ n) := by
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨2 ^ n', by rw [pow_succ]; ring⟩
  have hOdd3 : ∀ n : ℕ, Odd (3 ^ n) := fun n => (by norm_num : Odd (3 : ℕ)).pow
  have h2ge : ∀ n : ℕ, 1 ≤ n → 2 ≤ 2 ^ n := by
    intro n hn
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h3ge : ∀ n : ℕ, 1 ≤ n → 3 ≤ 3 ^ n := by
    intro n hn
    calc (3 : ℕ) = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  refine ⟨?_, ?_, ?_⟩ <;> intro p a b c hp hp3 ha hb hc
  · obtain ⟨x, hx⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨y, hy⟩ := hEven2 a ha
    obtain ⟨z, hz⟩ := hEven2 b hb
    obtain ⟨w, hw⟩ := hEven2 c hc
    have h1 := h2ge a ha
    have h2 := h2ge b hb
    have h3 := h2ge c hc
    exact ⟨⟨x + y + z + w, by omega⟩, by omega⟩
  · obtain ⟨x, hx⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨y, hy⟩ := hOdd3 a
    obtain ⟨z, hz⟩ := hEven2 b hb
    obtain ⟨w, hw⟩ := hEven2 c hc
    have h1 := h3ge a ha
    have h2 := h2ge b hb
    have h3 := h2ge c hc
    exact ⟨⟨x + y + 1 + z + w, by omega⟩, by omega⟩
  · obtain ⟨x, hx⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨y, hy⟩ := hOdd3 a
    obtain ⟨z, hz⟩ := hOdd3 b
    obtain ⟨w, hw⟩ := hEven2 c hc
    have h1 := h3ge a ha
    have h2 := h3ge b hb
    have h3 := h2ge c hc
    exact ⟨⟨x + y + z + 1 + w, by omega⟩, by omega⟩
